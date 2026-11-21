module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_FH/rmpmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmpmppStage0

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
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,3,8) true, Bracket.fact (3,5,7) true,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (2,4,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(422535856427/500000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(279/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(347/500)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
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
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,4,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (4,5,9) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (4,5,9) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,1,4,5,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨4,0,2,7,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨4,0,5,8,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨5,4,7,8,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨9,0,2,3,4⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨9,4,5,7,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 0 4 5 7 8 9

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 2 4 0 5 8 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 2 4 0 7 8 9

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 2 4 5 7 8 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 5 7 0 4 8 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 7 8 0 4 5 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 7 8 2 4 5 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 8 9 0 2 4 7

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 8 9 2 4 5 7

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (4,5,7,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (4,5,7,9)

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (4,7,8,9)

def clause22 : Clause := [(relation22.index facts true).getD []]

def terms23 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(7,8,9)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation26 : Relation := .fan (0,2,4) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (0,4,9) 8

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .fan (2,4,5) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (3,8,9) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (4,5,7) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (4,8,9) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨4,2,5,7,9⟩

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 0 4 2 5 7 8

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (2,4,7,8)

def clause34 : Clause := [(relation34.index facts false).getD []]

def terms35 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation36 : Relation := .affine (0,3,7,9)

def clause36 : Clause := [(relation36.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   clause35_holds S hs,
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[6, 38, 34],⟨areaIndex (2,4,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[4, 29, 13],⟨areaIndex (0,4,7),false,(694137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[2, 14, 11],⟨areaIndex (4,5,7),false,(10298/15625)⟩⟩, .regular ⟨.polynomial 3,[3, 18, 11],⟨areaIndex (4,8,9),false,(10298/15625)⟩⟩,
   .regular ⟨.polynomial 4,[46, 25, 44, 30, 6],⟨areaIndex (0,2,9),true,(23583/250000)⟩⟩, .regular ⟨.polynomial 5,[32, 26, 31, 29, 7],⟨areaIndex (2,5,9),true,(23583/250000)⟩⟩,
   .regular ⟨.polynomial 6,[41, 27, 39, 29, 12],⟨areaIndex (4,7,9),true,(25661/250000)⟩⟩, .regular ⟨.polynomial 7,[43, 18, 41, 21, 10],⟨areaIndex (4,5,8),true,(25703/250000)⟩⟩,
   .regular ⟨.polynomial 8,[0, 17, 22, 18, 5],⟨areaIndex (5,8,9),true,(28109/250000)⟩⟩, .regular ⟨.polynomial 9,[4, 28, 42, 34, 13],⟨areaIndex (2,4,9),true,(93141/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[24, 17, 3, 1, 6],⟨areaIndex (5,7,9),true,(115439/1000000)⟩⟩, .regular ⟨.polynomial 11,[21, 44, 18, 47, 0, 45, 9],⟨areaIndex (5,8,9),true,(30227/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(30227/250000)⟩, ⟨areaIndex (5,7,9),true,(115439/1000000)⟩, ⟨areaIndex (2,4,9),true,(93141/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(28109/250000)⟩, ⟨areaIndex (4,5,8),true,(25703/250000)⟩, ⟨areaIndex (4,7,9),true,(25661/250000)⟩,
   ⟨areaIndex (2,5,9),true,(23583/250000)⟩, ⟨areaIndex (0,2,9),true,(23583/250000)⟩, ⟨areaIndex (4,8,9),false,(10298/15625)⟩,
   ⟨areaIndex (4,5,7),false,(10298/15625)⟩, ⟨areaIndex (0,4,7),false,(694137/1000000)⟩, ⟨areaIndex (2,4,8),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[43, 2, 0, 52, 42, 34, 13],⟨areaIndex (0,8,9),true,(3361/25000)⟩⟩, .regular ⟨.polynomial 13,[42, 3, 20, 53, 0, 36, 12],⟨areaIndex (0,7,9),true,(123217/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[24, 4, 21, 38, 2, 37, 13],⟨areaIndex (5,7,9),true,(121407/1000000)⟩⟩, .regular ⟨.polynomial 15,[49, 0, 26, 47, 48, 25, 12],⟨areaIndex (0,8,9),true,(154429/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[52, 23, 46, 29, 49, 26, 16],⟨areaIndex (0,7,8),true,(96843/1000000)⟩⟩, .regular ⟨.polynomial 17,[41, 24, 11, 30, 7, 27, 17],⟨areaIndex (2,7,8),true,(19401/200000)⟩⟩,
   .regular ⟨.polynomial 18,[58, 25, 41, 2, 53, 38, 14],⟨areaIndex (0,2,7),true,(9943/62500)⟩⟩, .regular ⟨.polynomial 19,[43, 26, 35, 39, 42, 7, 15],⟨areaIndex (2,5,7),true,(77179/500000)⟩⟩,
   .regular ⟨.polynomial 20,[12, 33, 30],⟨areaIndex (4,5,7),true,(72203/250000)⟩⟩, .regular ⟨.polynomial 21,[21, 14, 6],⟨areaIndex (4,5,7),false,(621021/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[35, 15, 29],⟨areaIndex (4,8,9),true,(72161/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,4, true⟩,[26, 0, 7, 57, 29, 13],⟨areaIndex (2,4,8),false,(311951/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(311951/500000)⟩, ⟨areaIndex (4,8,9),true,(72161/250000)⟩, ⟨areaIndex (4,5,7),false,(621021/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(72203/250000)⟩, ⟨areaIndex (2,5,7),true,(77179/500000)⟩, ⟨areaIndex (0,2,7),true,(9943/62500)⟩,
   ⟨areaIndex (2,7,8),true,(19401/200000)⟩, ⟨areaIndex (0,7,8),true,(96843/1000000)⟩, ⟨areaIndex (0,8,9),true,(154429/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(121407/1000000)⟩, ⟨areaIndex (0,7,9),true,(123217/1000000)⟩, ⟨areaIndex (0,8,9),true,(3361/25000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,4,5, false⟩,[27, 1, 8, 58, 60, 38],⟨areaIndex (4,5,8),true,(103831/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, true⟩,[26, 4, 5, 48, 15, 39],⟨areaIndex (4,7,9),true,(4149/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[2, 39, 8, 49, 51, 45, 43],⟨areaIndex (3,7,9),true,(4829/40000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[5, 37, 40, 2, 67, 66, 8],⟨areaIndex (0,2,8),true,(194051/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,9, false⟩,[6, 38, 41, 3, 61, 58, 14],⟨areaIndex (0,8,9),true,(188053/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[7, 39, 42, 4, 53, 9],⟨areaIndex (2,5,8),true,(16217/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,5,9, false⟩,[8, 40, 43, 5, 44, 15],⟨areaIndex (5,8,9),true,(124227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,4,9, false⟩,[31, 0, 8, 6, 31],⟨areaIndex (4,8,9),false,(308507/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,0,2, false⟩,[0, 39, 6, 45, 72, 4, 27],⟨areaIndex (0,2,7),true,(201481/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[1, 40, 7, 46, 57, 3, 27],⟨areaIndex (2,5,7),true,(190669/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,5,9, false⟩,[2, 41, 8, 47, 48, 3],⟨areaIndex (5,7,9),true,(125487/1000000)⟩⟩, .regular ⟨.polynomial 23,[18, 17],⟨areaIndex (0,2,4),true,(350349/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(350349/500000)⟩, ⟨areaIndex (5,7,9),true,(125487/1000000)⟩, ⟨areaIndex (2,5,7),true,(190669/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(201481/1000000)⟩, ⟨areaIndex (4,8,9),false,(308507/500000)⟩, ⟨areaIndex (5,8,9),true,(124227/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(16217/125000)⟩, ⟨areaIndex (0,8,9),true,(188053/1000000)⟩, ⟨areaIndex (0,2,8),true,(194051/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(4829/40000)⟩, ⟨areaIndex (4,7,9),true,(4149/40000)⟩, ⟨areaIndex (4,5,8),true,(103831/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 24,[19, 43],⟨areaIndex (0,4,9),true,(696693/1000000)⟩⟩, .regular ⟨.polynomial 25,[19, 47],⟨areaIndex (2,4,5),true,(139371/200000)⟩⟩,
   .regular ⟨.polynomial 26,[44, 5, 61],⟨areaIndex (0,4,7),false,(73387/125000)⟩⟩, .regular ⟨.polynomial 0,[45, 11, 73],⟨areaIndex (2,4,8),false,(297263/500000)⟩⟩,
   .regular ⟨.polynomial 27,[43, 74, 11],⟨areaIndex (4,8,9),false,(149771/250000)⟩⟩, .regular ⟨.polynomial 28,[42, 64, 7],⟨areaIndex (4,5,7),false,(149477/250000)⟩⟩,
   .regular ⟨.polynomial 29,[60, 15, 49],⟨areaIndex (3,8,9),true,(12269/40000)⟩⟩, .regular ⟨.polynomial 30,[18, 56, 53],⟨areaIndex (4,5,7),true,(289831/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[57, 18, 51],⟨areaIndex (4,8,9),true,(11589/40000)⟩⟩, .regular ⟨.polynomial 4,[87, 35, 9, 71, 47],⟨areaIndex (0,2,9),true,(5947/62500)⟩⟩,
   .regular ⟨.polynomial 5,[73, 36, 72, 8, 48],⟨areaIndex (2,5,9),true,(94691/1000000)⟩⟩, .regular ⟨.polynomial 7,[83, 2, 81, 61, 50],⟨areaIndex (4,5,8),true,(20789/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(20789/200000)⟩, ⟨areaIndex (2,5,9),true,(94691/1000000)⟩, ⟨areaIndex (0,2,9),true,(5947/62500)⟩,
   ⟨areaIndex (4,8,9),true,(11589/40000)⟩, ⟨areaIndex (4,5,7),true,(289831/1000000)⟩, ⟨areaIndex (3,8,9),true,(12269/40000)⟩,
   ⟨areaIndex (4,5,7),false,(149477/250000)⟩, ⟨areaIndex (4,8,9),false,(149771/250000)⟩, ⟨areaIndex (2,4,8),false,(297263/500000)⟩,
   ⟨areaIndex (0,4,7),false,(73387/125000)⟩, ⟨areaIndex (2,4,5),true,(139371/200000)⟩, ⟨areaIndex (0,4,9),true,(696693/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 32,[71, 62, 38, 4, 49],⟨areaIndex (4,7,9),true,(103833/1000000)⟩⟩, .regular ⟨.polynomial 8,[1, 14, 63, 59, 7],⟨areaIndex (5,8,9),true,(64881/500000)⟩⟩,
   .regular ⟨.polynomial 9,[4, 69, 13, 75, 54],⟨areaIndex (2,4,9),true,(23389/250000)⟩⟩, .regular ⟨.polynomial 10,[65, 58, 2, 1, 10],⟨areaIndex (5,7,9),true,(8139/62500)⟩⟩,
   .regular ⟨.polynomial 33,[18, 86, 62, 16, 34, 88, 13],⟨areaIndex (2,5,8),true,(39141/250000)⟩⟩, .regular ⟨.polynomial 11,[63, 16, 60, 89, 1, 87, 14],⟨areaIndex (5,8,9),true,(145721/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[37, 3, 61, 18, 25, 77, 14],⟨areaIndex (0,7,9),true,(19283/125000)⟩⟩, .regular ⟨.polynomial 14,[65, 4, 62, 17, 1, 78, 15],⟨areaIndex (5,7,9),true,(36609/250000)⟩⟩,
   .regular ⟨.polynomial 16,[92, 63, 86, 69, 19, 66, 56],⟨areaIndex (0,7,8),true,(4857/50000)⟩⟩, .regular ⟨.polynomial 17,[19, 64, 10, 70, 6, 67, 57],⟨areaIndex (2,7,8),true,(19481/200000)⟩⟩,
   .regular ⟨.polynomial 20,[10, 71, 68],⟨areaIndex (4,5,7),true,(57989/200000)⟩⟩, .regular ⟨.polynomial 21,[59, 10, 3],⟨areaIndex (4,5,7),false,(594803/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(594803/1000000)⟩, ⟨areaIndex (4,5,7),true,(57989/200000)⟩, ⟨areaIndex (2,7,8),true,(19481/200000)⟩,
   ⟨areaIndex (0,7,8),true,(4857/50000)⟩, ⟨areaIndex (5,7,9),true,(36609/250000)⟩, ⟨areaIndex (0,7,9),true,(19283/125000)⟩,
   ⟨areaIndex (5,8,9),true,(145721/1000000)⟩, ⟨areaIndex (2,5,8),true,(39141/250000)⟩, ⟨areaIndex (5,7,9),true,(8139/62500)⟩,
   ⟨areaIndex (2,4,9),true,(23389/250000)⟩, ⟨areaIndex (5,8,9),true,(64881/500000)⟩, ⟨areaIndex (4,7,9),true,(103833/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 22,[73, 11, 67],⟨areaIndex (4,8,9),true,(289833/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,4, true⟩,[64, 0, 32, 95, 67, 10],⟨areaIndex (2,4,8),false,(590179/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,4,5, false⟩,[65, 1, 33, 96, 98, 76],⟨areaIndex (4,5,8),true,(103957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, true⟩,[64, 4, 29, 86, 12, 77],⟨areaIndex (4,7,9),true,(103981/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[2, 77, 6, 87, 89, 83, 21],⟨areaIndex (3,7,9),true,(63339/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[5, 75, 78, 2, 29, 104, 32],⟨areaIndex (0,2,8),true,(3234/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,9, false⟩,[6, 76, 79, 3, 29, 96, 11],⟨areaIndex (0,8,9),true,(198097/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,4,9, false⟩,[67, 13, 6, 4, 67],⟨areaIndex (4,8,9),false,(297697/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,0,2, false⟩,[0, 75, 4, 81, 32, 2, 22],⟨areaIndex (0,2,7),true,(104633/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[1, 76, 5, 82, 31, 16, 22],⟨areaIndex (2,5,7),true,(99777/500000)⟩⟩,
   .regular ⟨.polynomial 23,[13, 12],⟨areaIndex (0,2,4),true,(140279/200000)⟩⟩, .regular ⟨.polynomial 24,[14, 78],⟨areaIndex (0,4,9),true,(69699/100000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(69699/100000)⟩, ⟨areaIndex (0,2,4),true,(140279/200000)⟩, ⟨areaIndex (2,5,7),true,(99777/500000)⟩,
   ⟨areaIndex (0,2,7),true,(104633/500000)⟩, ⟨areaIndex (4,8,9),false,(297697/500000)⟩, ⟨areaIndex (0,8,9),true,(198097/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(3234/15625)⟩, ⟨areaIndex (3,7,9),true,(63339/500000)⟩, ⟨areaIndex (4,7,9),true,(103981/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(103957/1000000)⟩, ⟨areaIndex (2,4,8),false,(590179/1000000)⟩, ⟨areaIndex (4,8,9),true,(289833/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 25,[14, 82],⟨areaIndex (2,4,5),true,(139451/200000)⟩⟩, .regular ⟨.polynomial 26,[79, 4, 96],⟨areaIndex (0,4,7),false,(579311/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[80, 8, 108],⟨areaIndex (2,4,8),false,(581601/1000000)⟩⟩, .regular ⟨.polynomial 27,[78, 109, 8],⟨areaIndex (4,8,9),false,(7363/12500)⟩⟩,
   .regular ⟨.polynomial 28,[77, 99, 6],⟨areaIndex (4,5,7),false,(589023/1000000)⟩⟩, .regular ⟨.polynomial 29,[95, 12, 84],⟨areaIndex (3,8,9),true,(156339/500000)⟩⟩,
   .regular ⟨.polynomial 30,[15, 91, 88],⟨areaIndex (4,5,7),true,(289957/1000000)⟩⟩, .regular ⟨.polynomial 31,[92, 15, 86],⟨areaIndex (4,8,9),true,(289981/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[122, 29, 9, 106, 82],⟨areaIndex (0,2,9),true,(19057/200000)⟩⟩, .regular ⟨.polynomial 5,[108, 30, 107, 8, 83],⟨areaIndex (2,5,9),true,(94789/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[118, 2, 116, 96, 85],⟨areaIndex (4,5,8),true,(25993/250000)⟩⟩, .regular ⟨.polynomial 32,[106, 97, 32, 4, 84],⟨areaIndex (4,7,9),true,(103983/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(103983/1000000)⟩, ⟨areaIndex (4,5,8),true,(25993/250000)⟩, ⟨areaIndex (2,5,9),true,(94789/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(19057/200000)⟩, ⟨areaIndex (4,8,9),true,(289981/1000000)⟩, ⟨areaIndex (4,5,7),true,(289957/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(156339/500000)⟩, ⟨areaIndex (4,5,7),false,(589023/1000000)⟩, ⟨areaIndex (4,8,9),false,(7363/12500)⟩,
   ⟨areaIndex (2,4,8),false,(581601/1000000)⟩, ⟨areaIndex (0,4,7),false,(579311/1000000)⟩, ⟨areaIndex (2,4,5),true,(139451/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 9,[3, 103, 12, 109, 88],⟨areaIndex (2,4,9),true,(93607/1000000)⟩⟩, .regular ⟨.polynomial 33,[15, 119, 95, 14, 27, 121, 11],⟨areaIndex (2,5,8),true,(160271/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[96, 14, 93, 122, 30, 120, 12],⟨areaIndex (5,8,9),true,(150329/1000000)⟩⟩, .regular ⟨.polynomial 13,[30, 2, 94, 16, 20, 110, 12],⟨areaIndex (0,7,9),true,(79733/500000)⟩⟩,
   .regular ⟨.polynomial 14,[98, 3, 95, 15, 1, 111, 13],⟨areaIndex (5,7,9),true,(150499/1000000)⟩⟩, .regular ⟨.polynomial 16,[125, 96, 119, 102, 17, 99, 89],⟨areaIndex (0,7,8),true,(24293/250000)⟩⟩,
   .regular ⟨.polynomial 17,[17, 97, 8, 103, 5, 100, 90],⟨areaIndex (2,7,8),true,(19493/200000)⟩⟩, .regular ⟨.polynomial 20,[8, 104, 101],⟨areaIndex (4,5,7),true,(72493/250000)⟩⟩,
   .regular ⟨.polynomial 22,[105, 8, 99],⟨areaIndex (4,8,9),true,(289983/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,4, true⟩,[96, 0, 26, 127, 99, 8],⟨areaIndex (2,4,8),false,(580113/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, true⟩,[95, 2, 24, 117, 9, 108],⟨areaIndex (4,7,9),true,(104001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[1, 108, 4, 118, 120, 114, 17],⟨areaIndex (3,7,9),true,(128217/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(128217/1000000)⟩, ⟨areaIndex (4,7,9),true,(104001/1000000)⟩, ⟨areaIndex (2,4,8),false,(580113/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(289983/1000000)⟩, ⟨areaIndex (4,5,7),true,(72493/250000)⟩, ⟨areaIndex (2,7,8),true,(19493/200000)⟩,
   ⟨areaIndex (0,7,8),true,(24293/250000)⟩, ⟨areaIndex (5,7,9),true,(150499/1000000)⟩, ⟨areaIndex (0,7,9),true,(79733/500000)⟩,
   ⟨areaIndex (5,8,9),true,(150329/1000000)⟩, ⟨areaIndex (2,5,8),true,(160271/1000000)⟩, ⟨areaIndex (2,4,9),true,(93607/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[19, 106, 109, 13, 25, 135, 27],⟨areaIndex (0,2,8),true,(209581/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,9, false⟩,[20, 107, 110, 14, 25, 127, 9],⟨areaIndex (0,8,9),true,(40019/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,0,2, false⟩,[22, 105, 3, 111, 27, 1, 17],⟨areaIndex (0,2,7),true,(5279/25000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[23, 106, 4, 112, 26, 13, 17],⟨areaIndex (2,5,7),true,(20147/100000)⟩⟩,
   .regular ⟨.polynomial 23,[10, 9],⟨areaIndex (0,2,4),true,(701487/1000000)⟩⟩, .regular ⟨.polynomial 24,[11, 108],⟨areaIndex (0,4,9),true,(348511/500000)⟩⟩,
   .regular ⟨.polynomial 25,[11, 112],⟨areaIndex (2,4,5),true,(139463/200000)⟩⟩, .regular ⟨.polynomial 26,[109, 4, 126],⟨areaIndex (0,4,7),false,(577417/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[110, 7, 138],⟨areaIndex (2,4,8),false,(144749/250000)⟩⟩, .regular ⟨.polynomial 27,[108, 139, 7],⟨areaIndex (4,8,9),false,(293521/500000)⟩⟩,
   .regular ⟨.polynomial 28,[107, 129, 6],⟨areaIndex (4,5,7),false,(587107/1000000)⟩⟩, .regular ⟨.polynomial 29,[125, 11, 114],⟨areaIndex (3,8,9),true,(314217/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(314217/1000000)⟩, ⟨areaIndex (4,5,7),false,(587107/1000000)⟩, ⟨areaIndex (4,8,9),false,(293521/500000)⟩,
   ⟨areaIndex (2,4,8),false,(144749/250000)⟩, ⟨areaIndex (0,4,7),false,(577417/1000000)⟩, ⟨areaIndex (2,4,5),true,(139463/200000)⟩,
   ⟨areaIndex (0,4,9),true,(348511/500000)⟩, ⟨areaIndex (0,2,4),true,(701487/1000000)⟩, ⟨areaIndex (2,5,7),true,(20147/100000)⟩,
   ⟨areaIndex (0,2,7),true,(5279/25000)⟩, ⟨areaIndex (0,8,9),true,(40019/200000)⟩, ⟨areaIndex (0,2,8),true,(209581/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 31,[121, 13, 115],⟨areaIndex (4,8,9),true,(290001/1000000)⟩⟩, .regular ⟨.polynomial 4,[151, 24, 8, 135, 111],⟨areaIndex (0,2,9),true,(47651/500000)⟩⟩,
   .regular ⟨.polynomial 5,[137, 25, 136, 7, 112],⟨areaIndex (2,5,9),true,(47401/500000)⟩⟩, .regular ⟨.polynomial 7,[147, 2, 145, 125, 114],⟨areaIndex (4,5,8),true,(51987/500000)⟩⟩,
   .regular ⟨.polynomial 9,[2, 131, 10, 137, 116],⟨areaIndex (2,4,9),true,(23403/250000)⟩⟩, .regular ⟨.polynomial 33,[13, 147, 123, 12, 22, 149, 9],⟨areaIndex (2,5,8),true,(16113/100000)⟩⟩,
   .regular ⟨.polynomial 11,[124, 12, 121, 150, 25, 148, 10],⟨areaIndex (5,8,9),true,(75741/500000)⟩⟩, .regular ⟨.polynomial 13,[25, 2, 122, 14, 17, 138, 10],⟨areaIndex (0,7,9),true,(6421/40000)⟩⟩,
   .regular ⟨.polynomial 14,[126, 3, 123, 13, 1, 139, 11],⟨areaIndex (5,7,9),true,(37843/250000)⟩⟩, .regular ⟨.polynomial 16,[153, 124, 147, 130, 15, 127, 117],⟨areaIndex (0,7,8),true,(12147/125000)⟩⟩,
   .regular ⟨.polynomial 17,[15, 125, 7, 131, 5, 128, 118],⟨areaIndex (2,7,8),true,(48737/500000)⟩⟩, .regular ⟨.polynomial 20,[7, 132, 129],⟨areaIndex (4,5,7),true,(144987/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(144987/500000)⟩, ⟨areaIndex (2,7,8),true,(48737/500000)⟩, ⟨areaIndex (0,7,8),true,(12147/125000)⟩,
   ⟨areaIndex (5,7,9),true,(37843/250000)⟩, ⟨areaIndex (0,7,9),true,(6421/40000)⟩, ⟨areaIndex (5,8,9),true,(75741/500000)⟩,
   ⟨areaIndex (2,5,8),true,(16113/100000)⟩, ⟨areaIndex (2,4,9),true,(23403/250000)⟩, ⟨areaIndex (4,5,8),true,(51987/500000)⟩,
   ⟨areaIndex (2,5,9),true,(47401/500000)⟩, ⟨areaIndex (0,2,9),true,(47651/500000)⟩, ⟨areaIndex (4,8,9),true,(290001/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,2,4, true⟩,[123, 11, 22, 154, 126, 7],⟨areaIndex (2,4,8),false,(578111/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, true⟩,[122, 1, 21, 144, 8, 135],⟨areaIndex (4,7,9),true,(104003/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[1, 135, 3, 145, 147, 141, 14],⟨areaIndex (3,7,9),true,(64293/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[16, 133, 136, 11, 22, 162, 24],⟨areaIndex (0,2,8),true,(26289/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,9, false⟩,[17, 134, 137, 12, 22, 154, 8],⟨areaIndex (0,8,9),true,(200637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,0,2, false⟩,[19, 132, 3, 138, 24, 1, 15],⟨areaIndex (0,2,7),true,(21171/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[20, 133, 4, 139, 23, 12, 15],⟨areaIndex (2,5,7),true,(202003/1000000)⟩⟩, .regular ⟨.polynomial 23,[9, 8],⟨areaIndex (0,2,4),true,(1403/2000)⟩⟩,
   .regular ⟨.polynomial 24,[10, 135],⟨areaIndex (0,4,9),true,(348513/500000)⟩⟩, .regular ⟨.polynomial 25,[10, 139],⟨areaIndex (2,4,5),true,(174331/250000)⟩⟩,
   .regular ⟨.polynomial 26,[136, 4, 153],⟨areaIndex (0,4,7),false,(576867/1000000)⟩⟩, .regular ⟨.polynomial 27,[134, 165, 6],⟨areaIndex (4,8,9),false,(1173/2000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,8,9),false,(1173/2000)⟩, ⟨areaIndex (0,4,7),false,(576867/1000000)⟩, ⟨areaIndex (2,4,5),true,(174331/250000)⟩,
   ⟨areaIndex (0,4,9),true,(348513/500000)⟩, ⟨areaIndex (0,2,4),true,(1403/2000)⟩, ⟨areaIndex (2,5,7),true,(202003/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(21171/100000)⟩, ⟨areaIndex (0,8,9),true,(200637/1000000)⟩, ⟨areaIndex (0,2,8),true,(26289/125000)⟩,
   ⟨areaIndex (3,7,9),true,(64293/500000)⟩, ⟨areaIndex (4,7,9),true,(104003/1000000)⟩, ⟨areaIndex (2,4,8),false,(578111/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 28,[133, 155, 5],⟨areaIndex (4,5,7),false,(293287/500000)⟩⟩, .regular ⟨.polynomial 29,[151, 10, 140],⟨areaIndex (3,8,9),true,(157293/500000)⟩⟩,
   .regular ⟨.polynomial 31,[147, 12, 141],⟨areaIndex (4,8,9),true,(290003/1000000)⟩⟩, .regular ⟨.polynomial 4,[177, 22, 7, 161, 137],⟨areaIndex (0,2,9),true,(11913/125000)⟩⟩,
   .regular ⟨.polynomial 4,[178, 23, 8, 162, 141],⟨areaIndex (1,2,4),true,(106549/1000000)⟩⟩, .regular ⟨.polynomial 5,[164, 24, 163, 7, 139],⟨areaIndex (2,5,9),true,(23701/250000)⟩⟩,
   .regular ⟨.polynomial 7,[174, 3, 172, 152, 141],⟨areaIndex (4,5,8),true,(4159/40000)⟩⟩, .regular ⟨.polynomial 9,[3, 158, 10, 164, 143],⟨areaIndex (2,4,9),true,(93613/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[13, 174, 150, 12, 21, 176, 9],⟨areaIndex (2,5,8),true,(161373/1000000)⟩⟩, .regular ⟨.polynomial 11,[151, 12, 148, 177, 24, 175, 10],⟨areaIndex (5,8,9),true,(18971/125000)⟩⟩,
   .regular ⟨.polynomial 13,[24, 2, 149, 14, 17, 165, 21],⟨areaIndex (0,7,9),true,(160861/1000000)⟩⟩, .regular ⟨.polynomial 14,[153, 3, 150, 13, 1, 166, 22],⟨areaIndex (5,7,9),true,(151651/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(151651/1000000)⟩, ⟨areaIndex (0,7,9),true,(160861/1000000)⟩, ⟨areaIndex (5,8,9),true,(18971/125000)⟩,
   ⟨areaIndex (2,5,8),true,(161373/1000000)⟩, ⟨areaIndex (2,4,9),true,(93613/1000000)⟩, ⟨areaIndex (4,5,8),true,(4159/40000)⟩,
   ⟨areaIndex (2,5,9),true,(23701/250000)⟩, ⟨areaIndex (1,2,4),true,(106549/1000000)⟩, ⟨areaIndex (0,2,9),true,(11913/125000)⟩,
   ⟨areaIndex (4,8,9),true,(290003/1000000)⟩, ⟨areaIndex (3,8,9),true,(157293/500000)⟩, ⟨areaIndex (4,5,7),false,(293287/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 17,[14, 151, 6, 157, 4, 154, 144],⟨areaIndex (2,7,8),true,(3899/40000)⟩⟩, .regular ⟨.polynomial 34,[168, 0, 158],⟨areaIndex (2,4,8),true,(11339/40000)⟩⟩,
   .regular ⟨.polynomial 20,[7, 159, 156],⟨areaIndex (4,5,7),true,(11599/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,4, true⟩,[150, 12, 22, 181, 153, 7],⟨areaIndex (2,4,8),false,(18049/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[0, 161, 3, 171, 173, 167, 14],⟨areaIndex (3,7,9),true,(128679/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[16, 159, 162, 10, 21, 188, 23],⟨areaIndex (0,2,8),true,(105259/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,9, false⟩,[17, 160, 163, 11, 21, 180, 7],⟨areaIndex (0,8,9),true,(40159/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,0,2, false⟩,[19, 158, 29, 164, 23, 1, 15],⟨areaIndex (0,2,7),true,(211857/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[20, 159, 30, 165, 22, 11, 14],⟨areaIndex (2,5,7),true,(50537/250000)⟩⟩, .regular ⟨.polynomial 23,[35, 8],⟨areaIndex (0,2,4),true,(701501/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[9, 164],⟨areaIndex (2,4,5),true,(27893/40000)⟩⟩, .regular ⟨.polynomial 26,[161, 3, 178],⟨areaIndex (0,4,7),false,(7209/12500)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(7209/12500)⟩, ⟨areaIndex (2,4,5),true,(27893/40000)⟩, ⟨areaIndex (0,2,4),true,(701501/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(50537/250000)⟩, ⟨areaIndex (0,2,7),true,(211857/1000000)⟩, ⟨areaIndex (0,8,9),true,(40159/200000)⟩,
   ⟨areaIndex (0,2,8),true,(105259/500000)⟩, ⟨areaIndex (3,7,9),true,(128679/1000000)⟩, ⟨areaIndex (2,4,8),false,(18049/31250)⟩,
   ⟨areaIndex (4,5,7),true,(11599/40000)⟩, ⟨areaIndex (2,4,8),true,(11339/40000)⟩, ⟨areaIndex (2,7,8),true,(3899/40000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 27,[159, 190, 5],⟨areaIndex (4,8,9),false,(293171/500000)⟩⟩, .regular ⟨.polynomial 28,[158, 180, 4],⟨areaIndex (4,5,7),false,(586429/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[176, 9, 165],⟨areaIndex (3,8,9),true,(314679/1000000)⟩⟩, .regular ⟨.polynomial 33,[6, 193, 169, 5, 14, 195, 3],⟨areaIndex (2,5,8),true,(80719/500000)⟩⟩,
   .regular ⟨.polynomial 11,[170, 31, 167, 196, 16, 194, 4],⟨areaIndex (5,8,9),true,(151851/1000000)⟩⟩, .regular ⟨.polynomial 13,[43, 21, 168, 7, 10, 184, 13],⟨areaIndex (0,7,9),true,(80519/500000)⟩⟩,
   .regular ⟨.polynomial 14,[172, 22, 169, 7, 1, 185, 14],⟨areaIndex (5,7,9),true,(151807/1000000)⟩⟩, .regular ⟨.polynomial 35,[8],⟨areaIndex (2,3,4),false,(12107/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[167, 29, 13, 198, 206, 27, 190],⟨areaIndex (1,2,8),true,(96091/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,4, true⟩,[168, 30, 14, 199, 171, 25],⟨areaIndex (2,4,8),false,(57741/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[167, 19, 13, 189, 172, 202],⟨areaIndex (0,4,7),false,(576619/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[1, 180, 22, 190, 192, 186, 8],⟨areaIndex (3,7,9),true,(2011/15625)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(2011/15625)⟩, ⟨areaIndex (0,4,7),false,(576619/1000000)⟩, ⟨areaIndex (2,4,8),false,(57741/100000)⟩,
   ⟨areaIndex (1,2,8),true,(96091/1000000)⟩, ⟨areaIndex (2,3,4),false,(12107/40000)⟩, ⟨areaIndex (5,7,9),true,(151807/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(80519/500000)⟩, ⟨areaIndex (5,8,9),true,(151851/1000000)⟩, ⟨areaIndex (2,5,8),true,(80719/500000)⟩,
   ⟨areaIndex (3,8,9),true,(314679/1000000)⟩, ⟨areaIndex (4,5,7),false,(586429/1000000)⟩, ⟨areaIndex (4,8,9),false,(293171/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,9, false⟩,[10, 178, 181, 29, 39, 198, 6],⟨areaIndex (0,8,9),true,(200853/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[12, 176, 47, 182, 32, 4, 195],⟨areaIndex (1,2,7),true,(95697/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[13, 177, 48, 183, 15, 10, 32],⟨areaIndex (2,5,7),true,(202189/1000000)⟩⟩, .regular ⟨.polynomial 27,[174, 205, 2],⟨areaIndex (4,8,9),false,(146571/250000)⟩⟩,
   .regular ⟨.polynomial 28,[173, 195, 1],⟨areaIndex (4,5,7),false,(146597/250000)⟩⟩, .regular ⟨.polynomial 29,[191, 5, 180],⟨areaIndex (3,8,9),true,(19669/62500)⟩⟩,
   .regular ⟨.polynomial 33,[3, 208, 184, 20, 29, 210, 7],⟨areaIndex (2,5,8),true,(2523/15625)⟩⟩, .regular ⟨.polynomial 11,[185, 46, 182, 211, 12, 209, 8],⟨areaIndex (5,8,9),true,(151903/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[58, 36, 183, 22, 7, 199, 10],⟨areaIndex (0,7,9),true,(161091/1000000)⟩⟩, .regular ⟨.polynomial 14,[187, 37, 184, 22, 1, 200, 11],⟨areaIndex (5,7,9),true,(151857/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,4, true⟩,[181, 43, 9, 212, 184, 38],⟨areaIndex (2,4,8),false,(72169/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[180, 32, 8, 202, 185, 215],⟨areaIndex (0,4,7),false,(288289/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(288289/500000)⟩, ⟨areaIndex (2,4,8),false,(72169/125000)⟩, ⟨areaIndex (5,7,9),true,(151857/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(161091/1000000)⟩, ⟨areaIndex (5,8,9),true,(151903/1000000)⟩, ⟨areaIndex (2,5,8),true,(2523/15625)⟩,
   ⟨areaIndex (3,8,9),true,(19669/62500)⟩, ⟨areaIndex (4,5,7),false,(146597/250000)⟩, ⟨areaIndex (4,8,9),false,(146571/250000)⟩,
   ⟨areaIndex (2,5,7),true,(202189/1000000)⟩, ⟨areaIndex (1,2,7),true,(95697/1000000)⟩, ⟨areaIndex (0,8,9),true,(200853/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[1, 193, 35, 203, 205, 199, 6],⟨areaIndex (3,7,9),true,(16089/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,9, false⟩,[8, 191, 194, 42, 52, 211, 4],⟨areaIndex (0,8,9),true,(20087/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[10, 189, 60, 195, 27, 7, 44],⟨areaIndex (2,5,7),true,(101103/500000)⟩⟩, .regular ⟨.polynomial 27,[186, 217, 1],⟨areaIndex (4,8,9),false,(586267/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[185, 207, 1],⟨areaIndex (4,5,7),false,(586371/1000000)⟩⟩, .regular ⟨.polynomial 29,[203, 4, 192],⟨areaIndex (3,8,9),true,(39339/125000)⟩⟩,
   .regular ⟨.polynomial 33,[3, 220, 196, 32, 41, 222, 6],⟨areaIndex (2,5,8),true,(161487/1000000)⟩⟩, .regular ⟨.polynomial 11,[197, 58, 194, 223, 9, 221, 7],⟨areaIndex (5,8,9),true,(75961/500000)⟩⟩,
   .regular ⟨.polynomial 13,[70, 48, 195, 34, 6, 211, 9],⟨areaIndex (0,7,9),true,(16111/100000)⟩⟩, .regular ⟨.polynomial 14,[199, 49, 196, 34, 1, 212, 10],⟨areaIndex (5,7,9),true,(37969/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,4, true⟩,[193, 55, 8, 224, 196, 50],⟨areaIndex (2,4,8),false,(115467/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[192, 44, 8, 214, 197, 227],⟨areaIndex (0,4,7),false,(576561/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(576561/1000000)⟩, ⟨areaIndex (2,4,8),false,(115467/200000)⟩, ⟨areaIndex (5,7,9),true,(37969/250000)⟩,
   ⟨areaIndex (0,7,9),true,(16111/100000)⟩, ⟨areaIndex (5,8,9),true,(75961/500000)⟩, ⟨areaIndex (2,5,8),true,(161487/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(39339/125000)⟩, ⟨areaIndex (4,5,7),false,(586371/1000000)⟩, ⟨areaIndex (4,8,9),false,(586267/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(101103/500000)⟩, ⟨areaIndex (0,8,9),true,(20087/100000)⟩, ⟨areaIndex (3,7,9),true,(16089/125000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[1, 205, 47, 215, 217, 211, 6],⟨areaIndex (3,7,9),true,(64357/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,9, false⟩,[8, 203, 206, 54, 64, 223, 4],⟨areaIndex (0,8,9),true,(200877/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[10, 201, 72, 207, 39, 7, 56],⟨areaIndex (2,5,7),true,(202211/1000000)⟩⟩, .regular ⟨.polynomial 28,[196, 218, 0],⟨areaIndex (4,5,7),false,(293183/500000)⟩⟩,
   .regular ⟨.polynomial 29,[214, 3, 203],⟨areaIndex (3,8,9),true,(157357/500000)⟩⟩, .regular ⟨.polynomial 11,[207, 68, 204, 233, 7, 231, 5],⟨areaIndex (5,8,9),true,(151929/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[80, 58, 205, 44, 4, 221, 7],⟨areaIndex (0,7,9),true,(40279/250000)⟩⟩, .regular ⟨.polynomial 14,[209, 59, 206, 44, 1, 222, 8],⟨areaIndex (5,7,9),true,(151881/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,4, true⟩,[203, 65, 6, 234, 206, 60],⟨areaIndex (2,4,8),false,(36083/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[202, 54, 6, 224, 207, 237],⟨areaIndex (0,4,7),false,(144139/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[1, 215, 57, 225, 227, 221, 5],⟨areaIndex (3,7,9),true,(25743/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,9, false⟩,[7, 213, 216, 64, 74, 233, 4],⟨areaIndex (0,8,9),true,(200879/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(200879/1000000)⟩, ⟨areaIndex (3,7,9),true,(25743/200000)⟩, ⟨areaIndex (0,4,7),false,(144139/250000)⟩,
   ⟨areaIndex (2,4,8),false,(36083/62500)⟩, ⟨areaIndex (5,7,9),true,(151881/1000000)⟩, ⟨areaIndex (0,7,9),true,(40279/250000)⟩,
   ⟨areaIndex (5,8,9),true,(151929/1000000)⟩, ⟨areaIndex (3,8,9),true,(157357/500000)⟩, ⟨areaIndex (4,5,7),false,(293183/500000)⟩,
   ⟨areaIndex (2,5,7),true,(202211/1000000)⟩, ⟨areaIndex (0,8,9),true,(200877/1000000)⟩, ⟨areaIndex (3,7,9),true,(64357/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 29,[222, 1, 211],⟨areaIndex (3,8,9),true,(62943/200000)⟩⟩, .regular ⟨.polynomial 11,[215, 76, 212, 241, 5, 239, 3],⟨areaIndex (5,8,9),true,(37983/250000)⟩⟩,
   .regular ⟨.polynomial 13,[88, 66, 213, 52, 2, 229, 5],⟨areaIndex (0,7,9),true,(80559/500000)⟩⟩, .regular ⟨.polynomial 14,[217, 67, 214, 52, 1, 230, 6],⟨areaIndex (5,7,9),true,(37971/250000)⟩⟩,
   .regular ⟨.polynomial 36,[245, 1, 5],⟨areaIndex (0,3,9),true,(382833/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(382833/1000000)⟩, ⟨areaIndex (5,7,9),true,(37971/250000)⟩, ⟨areaIndex (0,7,9),true,(80559/500000)⟩,
   ⟨areaIndex (5,8,9),true,(37983/250000)⟩, ⟨areaIndex (3,8,9),true,(62943/200000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(382833/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(80559/500000)⟩, ⟨areaIndex (1,2,7),true,(95697/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,4),false,(12107/40000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(11339/40000)⟩,
   ⟨areaIndex (3,8,9),true,(62943/200000)⟩, ⟨areaIndex (4,5,7),true,(11599/40000)⟩, ⟨areaIndex (4,5,9),true,(347/500)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(37971/250000)⟩, ⟨areaIndex (5,8,9),true,(37983/250000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state17.contains) = true := by decide +kernel
  intro e he
  exact hb18 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmpmppStage0
