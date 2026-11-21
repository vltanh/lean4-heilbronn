module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_FH/rpmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RpmmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(168467/200000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(881577/1000000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((21133/200000),(907/1000)), ((119863/1000000),(448587/500000)), ((21133/200000),(645551/1000000)), ((277727/1000000),(907/1000)), ((71/100),(1)), ((119863/1000000),(595037/1000000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) true,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (5,7,9) false, Bracket.fact (5,8,9) false, Bracket.fact (0,2,7) true,
   Bracket.fact (0,7,9) false, Bracket.fact (1,7,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) true, Bracket.fact (0,4,7) false,
   Bracket.fact (0,4,8) false, Bracket.fact (2,4,7) true, Bracket.fact (1,3,7) true,
   Bracket.fact (1,3,8) true, Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true,
   Bracket.fact (3,5,7) true, Bracket.fact (0,3,8) true, Bracket.fact (2,4,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(422535856427/500000000000)⟩, ⟨areaIndex (3,4,5),false,(116807/200000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(347/500)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(14375809/62500000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (84884049911/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (14375809/62500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms1 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause1 : Clause := [(terms1.index facts).getD []]

theorem clause1_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause1).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms1 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms1,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation2 : Relation := .fan (0,3,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,2,3,4,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,1,4,5,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨4,0,2,3,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨4,0,2,7,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨4,0,3,8,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,0,5,8,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨8,2,4,5,7⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨8,4,5,7,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨9,0,2,3,4⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 7 8 0 2 3 9

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 7 8 0 4 5 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 7 8 2 4 5 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 8 9 2 4 5 7

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (0,3,7,8)

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (0,4,7,8)

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (2,4,7,8)

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (4,5,7,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (4,7,8,9)

def clause21 : Clause := [(relation21.index facts true).getD []]

def terms22 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(7,8,9)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation25 : Relation := .fan (3,8,9) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (4,5,7) 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (4,8,9) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .plucker ⟨4,2,5,7,9⟩

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .plucker ⟨7,0,3,4,8⟩

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 2 7 0 3 4 9

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 3 7 0 2 4 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 3 7 0 2 4 9

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 3 7 0 4 8 9

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 7 9 0 3 4 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 8 9 0 2 3 4

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (0,2,3,4)

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .affine (0,3,4,9)

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .affine (0,4,7,9)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (2,3,7,8)

def clause40 : Clause := [(relation40.index facts false).getD []]

def terms41 : SignedPoly := [((1),[(3,4,7),(3,4,9)]), ((-1023/1000),[(3,4,7)]), ((1023/1000),[(4,7,9)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 7) (c := 2) (d := 9) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation42 : Relation := .plucker ⟨7,0,2,3,8⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   clause1_holds S hs,
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   clause41_holds S hs,
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[6, 25],⟨areaIndex (2,7,8),false,(281727/1000000)⟩⟩, .regular ⟨.polynomial 1,[6, 15],⟨areaIndex (4,7,8),false,(248991/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[7, 33, 30],⟨areaIndex (3,4,8),false,(476841/1000000)⟩⟩, .regular ⟨.polynomial 3,[38, 31, 37, 34, 8],⟨areaIndex (0,2,8),true,(126653/500000)⟩⟩,
   .regular ⟨.polynomial 4,[40, 22, 38, 27, 6],⟨areaIndex (0,2,9),true,(23583/250000)⟩⟩, .regular ⟨.polynomial 5,[29, 23, 28, 26, 7],⟨areaIndex (2,5,9),true,(23583/250000)⟩⟩,
   .regular ⟨.polynomial 6,[40, 21, 39, 24, 9],⟨areaIndex (2,3,4),true,(146663/1000000)⟩⟩, .regular ⟨.polynomial 7,[36, 25, 34, 27, 13],⟨areaIndex (4,7,9),true,(25661/250000)⟩⟩,
   .regular ⟨.polynomial 8,[11, 5, 36, 23, 41],⟨areaIndex (4,8,9),false,(37017/62500)⟩⟩, .regular ⟨.polynomial 9,[39, 18, 37, 20, 12],⟨areaIndex (4,5,8),true,(25703/250000)⟩⟩,
   .regular ⟨.polynomial 10,[29, 18, 27, 0, 8],⟨areaIndex (2,5,8),true,(142609/1000000)⟩⟩, .regular ⟨.polynomial 11,[1, 18, 20, 19, 9],⟨areaIndex (5,8,9),true,(142609/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(142609/1000000)⟩, ⟨areaIndex (2,5,8),true,(142609/1000000)⟩, ⟨areaIndex (4,5,8),true,(25703/250000)⟩,
   ⟨areaIndex (4,8,9),false,(37017/62500)⟩, ⟨areaIndex (4,7,9),true,(25661/250000)⟩, ⟨areaIndex (2,3,4),true,(146663/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(23583/250000)⟩, ⟨areaIndex (0,2,9),true,(23583/250000)⟩, ⟨areaIndex (0,2,8),true,(126653/500000)⟩,
   ⟨areaIndex (3,4,8),false,(476841/1000000)⟩, ⟨areaIndex (4,7,8),false,(248991/1000000)⟩, ⟨areaIndex (2,7,8),false,(281727/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[7, 27, 39, 34, 16],⟨areaIndex (2,4,9),true,(93141/1000000)⟩⟩, .regular ⟨.polynomial 13,[48, 20, 35, 38, 8, 27, 12],⟨areaIndex (0,3,9),true,(17221/125000)⟩⟩,
   .regular ⟨.polynomial 14,[44, 21, 40, 24, 41, 22, 14],⟨areaIndex (0,7,8),true,(96843/1000000)⟩⟩, .regular ⟨.polynomial 15,[36, 22, 9, 25, 2, 23, 15],⟨areaIndex (2,7,8),true,(19401/200000)⟩⟩,
   .regular ⟨.polynomial 16,[37, 23, 28, 32, 36, 4, 7],⟨areaIndex (2,5,7),true,(7007/40000)⟩⟩, .regular ⟨.polynomial 17,[49, 2, 31],⟨areaIndex (0,3,8),true,(282843/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[46, 3, 28],⟨areaIndex (0,4,7),true,(282843/1000000)⟩⟩, .regular ⟨.polynomial 19,[39, 3, 29],⟨areaIndex (2,4,8),true,(56601/200000)⟩⟩,
   .regular ⟨.polynomial 20,[10, 30, 28],⟨areaIndex (4,5,7),true,(72203/250000)⟩⟩, .regular ⟨.polynomial 21,[31, 13, 28],⟨areaIndex (4,8,9),true,(72161/250000)⟩⟩,
   .regular ⟨.polynomial 22,[15],⟨areaIndex (2,4,5),false,(853337/1000000)⟩⟩, .regular ⟨.polynomial 22,[44],⟨areaIndex (2,3,4),false,(153/500)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,4,5),false,(853337/1000000)⟩, ⟨areaIndex (4,8,9),true,(72161/250000)⟩,
   ⟨areaIndex (4,5,7),true,(72203/250000)⟩, ⟨areaIndex (2,4,8),true,(56601/200000)⟩, ⟨areaIndex (0,4,7),true,(282843/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(282843/1000000)⟩, ⟨areaIndex (2,5,7),true,(7007/40000)⟩, ⟨areaIndex (2,7,8),true,(19401/200000)⟩,
   ⟨areaIndex (0,7,8),true,(96843/1000000)⟩, ⟨areaIndex (0,3,9),true,(17221/125000)⟩, ⟨areaIndex (2,4,9),true,(93141/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[30, 4, 52, 20, 30],⟨areaIndex (0,2,8),false,(126393/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,3, true⟩,[31, 5, 53, 21, 60, 30],⟨areaIndex (0,3,8),false,(231267/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[32, 6, 54, 22, 21, 29],⟨areaIndex (0,8,9),false,(98959/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[33, 7, 55, 23, 60, 20],⟨areaIndex (3,4,8),true,(11913/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,2, false⟩,[33, 0, 56, 10, 63, 62],⟨areaIndex (0,2,8),true,(4007/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,9, false⟩,[34, 1, 57, 11, 15, 56],⟨areaIndex (0,8,9),true,(123171/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, true⟩,[35, 2, 58, 12, 36, 23],⟨areaIndex (2,4,8),false,(475171/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[36, 3, 59, 13, 26, 53, 18],⟨areaIndex (2,8,9),true,(4671/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,4,9, false⟩,[37, 4, 60, 14, 35, 47],⟨areaIndex (4,8,9),false,(60031/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,2,9, false⟩,[7, 47, 18, 65, 28, 55, 1],⟨areaIndex (2,7,9),true,(11669/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,4,5, false⟩,[37, 12, 4, 62, 64, 45],⟨areaIndex (4,5,8),true,(103831/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[12, 14, 18, 55, 12],⟨areaIndex (4,5,7),false,(292581/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(292581/500000)⟩, ⟨areaIndex (4,5,8),true,(103831/1000000)⟩, ⟨areaIndex (2,7,9),true,(11669/125000)⟩,
   ⟨areaIndex (4,8,9),false,(60031/125000)⟩, ⟨areaIndex (2,8,9),true,(4671/50000)⟩, ⟨areaIndex (2,4,8),false,(475171/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(123171/500000)⟩, ⟨areaIndex (0,2,8),true,(4007/15625)⟩, ⟨areaIndex (3,4,8),true,(11913/50000)⟩,
   ⟨areaIndex (0,8,9),false,(98959/200000)⟩, ⟨areaIndex (0,3,8),false,(231267/500000)⟩, ⟨areaIndex (0,2,8),false,(126393/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,4,9, true⟩,[13, 15, 19, 56, 23, 47],⟨areaIndex (4,7,9),true,(53579/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[14, 2, 26, 17, 13, 38],⟨areaIndex (3,4,8),false,(226301/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[7, 48, 22, 58, 14, 0],⟨areaIndex (3,4,7),false,(41439/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[8, 49, 23, 59, 61, 54, 52],⟨areaIndex (3,7,9),true,(129403/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[4, 48, 50, 5, 41, 1],⟨areaIndex (3,4,8),false,(446407/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,0,2, false⟩,[8, 48, 4, 51, 75, 12, 36],⟨areaIndex (0,2,7),true,(24663/100000)⟩⟩,
   .regular ⟨.polynomial 0,[27, 26],⟨areaIndex (0,2,4),true,(350349/500000)⟩⟩, .regular ⟨.polynomial 23,[28, 50],⟨areaIndex (0,4,9),true,(696693/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[28, 52],⟨areaIndex (2,4,5),true,(139371/200000)⟩⟩, .regular ⟨.polynomial 25,[59, 5, 52],⟨areaIndex (3,8,9),true,(315403/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[11, 56, 54],⟨areaIndex (4,5,7),true,(289831/1000000)⟩⟩, .regular ⟨.polynomial 27,[57, 10, 54],⟨areaIndex (4,8,9),true,(146579/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(146579/500000)⟩, ⟨areaIndex (4,5,7),true,(289831/1000000)⟩, ⟨areaIndex (3,8,9),true,(315403/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(139371/200000)⟩, ⟨areaIndex (0,4,9),true,(696693/1000000)⟩, ⟨areaIndex (0,2,4),true,(350349/500000)⟩,
   ⟨areaIndex (0,2,7),true,(24663/100000)⟩, ⟨areaIndex (3,4,8),false,(446407/1000000)⟩, ⟨areaIndex (3,7,9),true,(129403/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(41439/125000)⟩, ⟨areaIndex (3,4,8),false,(226301/500000)⟩, ⟨areaIndex (4,7,9),true,(53579/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 4,[84, 35, 5, 71, 50],⟨areaIndex (0,2,9),true,(5947/62500)⟩⟩, .regular ⟨.polynomial 5,[73, 36, 72, 4, 51],⟨areaIndex (2,5,9),true,(94691/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[85, 65, 83, 72, 26],⟨areaIndex (0,3,9),true,(280827/1000000)⟩⟩, .regular ⟨.polynomial 6,[54, 27, 84, 38, 8],⟨areaIndex (3,4,9),false,(18257/62500)⟩⟩,
   .regular ⟨.polynomial 8,[85, 4, 80, 67, 55],⟨areaIndex (3,4,8),true,(48197/200000)⟩⟩, .regular ⟨.polynomial 29,[73, 64, 40, 6, 30],⟨areaIndex (4,7,9),true,(107269/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[86, 64, 35, 68, 15],⟨areaIndex (0,7,8),true,(26359/250000)⟩⟩, .regular ⟨.polynomial 12,[6, 70, 11, 77, 59],⟨areaIndex (2,4,9),true,(23389/250000)⟩⟩,
   .regular ⟨.polynomial 31,[89, 22, 71, 14, 5, 76, 59],⟨areaIndex (2,3,7),true,(129343/1000000)⟩⟩, .regular ⟨.polynomial 32,[14, 71, 37, 89, 85, 0, 18],⟨areaIndex (0,2,8),true,(62449/200000)⟩⟩,
   .regular ⟨.polynomial 32,[15, 72, 38, 90, 86, 1, 33],⟨areaIndex (3,4,7),true,(25593/125000)⟩⟩, .regular ⟨.polynomial 33,[16, 19, 3, 91, 10, 0, 62],⟨areaIndex (2,3,7),true,(135041/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(135041/1000000)⟩, ⟨areaIndex (3,4,7),true,(25593/125000)⟩, ⟨areaIndex (0,2,8),true,(62449/200000)⟩,
   ⟨areaIndex (2,3,7),true,(129343/1000000)⟩, ⟨areaIndex (2,4,9),true,(23389/250000)⟩, ⟨areaIndex (0,7,8),true,(26359/250000)⟩,
   ⟨areaIndex (4,7,9),true,(107269/1000000)⟩, ⟨areaIndex (3,4,8),true,(48197/200000)⟩, ⟨areaIndex (3,4,9),false,(18257/62500)⟩,
   ⟨areaIndex (0,3,9),true,(280827/1000000)⟩, ⟨areaIndex (2,5,9),true,(94691/1000000)⟩, ⟨areaIndex (0,2,9),true,(5947/62500)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 34,[88, 20, 12, 92, 16, 74, 21],⟨areaIndex (0,8,9),true,(313987/1000000)⟩⟩, .regular ⟨.polynomial 34,[89, 21, 13, 93, 17, 75, 34],⟨areaIndex (3,4,7),true,(210371/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[17, 69, 12, 72, 6, 70, 62],⟨areaIndex (2,7,8),true,(19481/200000)⟩⟩, .regular ⟨.polynomial 35,[96, 70, 91, 23, 45, 9, 22],⟨areaIndex (0,7,9),true,(47901/200000)⟩⟩,
   .regular ⟨.polynomial 36,[97, 32, 21, 18, 40, 37, 31],⟨areaIndex (0,2,3),true,(139957/500000)⟩⟩, .regular ⟨.polynomial 37,[71, 98, 41],⟨areaIndex (0,2,3),false,(493577/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[99, 69, 14],⟨areaIndex (0,3,9),false,(478249/1000000)⟩⟩, .regular ⟨.polynomial 38,[100, 16, 70],⟨areaIndex (3,4,9),true,(9469/100000)⟩⟩,
   .regular ⟨.polynomial 17,[100, 13, 82],⟨areaIndex (0,3,8),true,(72859/250000)⟩⟩, .regular ⟨.polynomial 39,[72, 5, 15],⟨areaIndex (0,4,7),false,(533363/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[10, 7, 84],⟨areaIndex (2,3,8),true,(162723/500000)⟩⟩, .regular ⟨.polynomial 19,[91, 8, 81],⟨areaIndex (2,4,8),true,(56681/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(56681/200000)⟩, ⟨areaIndex (2,3,8),true,(162723/500000)⟩, ⟨areaIndex (0,4,7),false,(533363/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(72859/250000)⟩, ⟨areaIndex (3,4,9),true,(9469/100000)⟩, ⟨areaIndex (0,3,9),false,(478249/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(493577/1000000)⟩, ⟨areaIndex (0,2,3),true,(139957/500000)⟩, ⟨areaIndex (0,7,9),true,(47901/200000)⟩,
   ⟨areaIndex (2,7,8),true,(19481/200000)⟩, ⟨areaIndex (3,4,7),true,(210371/1000000)⟩, ⟨areaIndex (0,8,9),true,(313987/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 21,[82, 18, 79],⟨areaIndex (4,8,9),true,(293269/1000000)⟩⟩, .support 41 ⟨areaIndex (3,4,7), areaIndex (3,4,9), areaIndex (4,7,9), (1023/1000)⟩ [11, 21] ⟨areaIndex (4,7,9),true,(1503/10000)⟩,
   .regular ⟨.polynomial 22,[29],⟨areaIndex (2,3,4),false,(60629/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,3, true⟩,[81, 3, 103, 17, 10, 80],⟨areaIndex (0,3,8),false,(91377/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[81, 23, 104, 7, 27, 98, 20],⟨areaIndex (2,8,9),true,(93801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,4,9, false⟩,[82, 24, 105, 8, 80, 9],⟨areaIndex (4,8,9),false,(471153/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,2,9, false⟩,[2, 92, 23, 110, 29, 100, 1],⟨areaIndex (2,7,9),true,(93601/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,2,9, false⟩,[9, 89, 24, 107, 30, 23, 0],⟨areaIndex (2,8,9),true,(46921/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[83, 7, 19, 108, 83],⟨areaIndex (0,8,9),false,(123467/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,3, true⟩,[84, 8, 20, 109, 15, 6, 103],⟨areaIndex (2,3,8),false,(18183/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,3,4, false⟩,[85, 9, 21, 110, 115, 14],⟨areaIndex (3,4,8),true,(60313/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,3,9, false⟩,[86, 10, 22, 111, 16, 31],⟨areaIndex (3,8,9),false,(361311/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(361311/1000000)⟩, ⟨areaIndex (3,4,8),true,(60313/250000)⟩, ⟨areaIndex (2,3,8),false,(18183/50000)⟩,
   ⟨areaIndex (0,8,9),false,(123467/250000)⟩, ⟨areaIndex (2,8,9),true,(46921/500000)⟩, ⟨areaIndex (2,7,9),true,(93601/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(471153/1000000)⟩, ⟨areaIndex (2,8,9),true,(93801/1000000)⟩, ⟨areaIndex (0,3,8),false,(91377/200000)⟩,
   ⟨areaIndex (2,3,4),false,(60629/200000)⟩, ⟨areaIndex (4,7,9),true,(1503/10000)⟩, ⟨areaIndex (4,8,9),true,(293269/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,3,9, true⟩,[2, 98, 21, 24, 106, 38],⟨areaIndex (3,7,9),true,(17613/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,3, true⟩,[1, 92, 0, 99, 3, 107],⟨areaIndex (2,3,7),false,(152513/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,8, true⟩,[2, 93, 1, 100, 15, 6],⟨areaIndex (2,7,8),true,(107923/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,4,8, false⟩,[3, 94, 2, 101, 4, 14],⟨areaIndex (4,7,8),true,(137583/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,0,2, false⟩,[10, 95, 14, 0, 45, 30, 39],⟨areaIndex (0,2,7),true,(283933/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,0,8, false⟩,[11, 96, 15, 1, 117, 8],⟨areaIndex (0,7,8),false,(110241/500000)⟩⟩,
   .regular ⟨.polynomial 42,[1, 104, 122, 3, 4],⟨areaIndex (0,7,8),true,(238947/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(238947/1000000)⟩, ⟨areaIndex (0,7,8),false,(110241/500000)⟩, ⟨areaIndex (0,2,7),true,(283933/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(137583/1000000)⟩, ⟨areaIndex (2,7,8),true,(107923/1000000)⟩, ⟨areaIndex (2,3,7),false,(152513/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(17613/125000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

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
  exact false_of_endpoints (l := 0) (u := 1)
    (index := areaIndex (0,7,8)) (low := (238947/1000000))
    (high := (110241/500000)) hb8
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RpmmpStage0
