module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmmmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmmmppStage0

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false, Bracket.fact (1,3,7) false,
   Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (0,4,8) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (5,7,9) true,
   Bracket.fact (3,5,8) true, Bracket.fact (0,8,9) false, Bracket.fact (2,4,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(179868435341/200000000000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(454853/3125000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(20131564659/200000000000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(93/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩]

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
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (454853/3125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (20131564659/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,2,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,4,5) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,2,3,8,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,0,3,4,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 0 2 4 5 7 8

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 0 4 2 5 7 8

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 2 4 0 3 8 9

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 4 5 0 2 3 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 5 7 0 2 4 8

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .affine (0,2,3,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,3,8,9)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (4,5,7,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def terms16 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms17 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation19 : Relation := .fan (0,2,9) 7

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .fan (0,3,9) 8

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .fan (2,4,5) 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 0 8 2 3 4 5

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 0 9 2 3 7 8

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 4 8 0 2 3 9

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,4,8,9)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (2,3,7,8)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (2,4,5,7)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 0 9 2 4 7 8

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 7 8 0 2 4 5

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (2,4,7,8)

def clause31 : Clause := [(relation31.index facts false).getD []]

def terms32 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation33 : Relation := .six 2 5 1 3 4 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (1,2,4,7)

def clause34 : Clause := [(relation34.index facts true).getD []]

def terms35 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation36 : Relation := .affine (0,3,7,8)

def clause36 : Clause := [(relation36.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   clause16_holds S hs,
   clause17_holds S hs,
   clause18_holds S hs,
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   clause32_holds S hs,
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   clause35_holds S hs,
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[4, 39, 17],⟨areaIndex (0,4,7),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[5, 39, 33],⟨areaIndex (2,4,8),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[2, 19, 17],⟨areaIndex (4,5,7),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 3,[45, 31, 40, 38, 5],⟨areaIndex (0,2,8),true,(114959/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[45, 23, 41, 27, 9],⟨areaIndex (2,4,9),true,(108503/1000000)⟩⟩, .regular ⟨.polynomial 5,[46, 18, 1, 22, 3],⟨areaIndex (0,2,7),true,(108159/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[24, 19, 23, 20, 4],⟨areaIndex (2,5,7),true,(105223/1000000)⟩⟩, .regular ⟨.polynomial 7,[40, 23, 39, 25, 11],⟨areaIndex (4,5,8),true,(25661/250000)⟩⟩,
   .regular ⟨.polynomial 8,[14, 49, 15, 48, 0, 2, 5],⟨areaIndex (0,2,8),true,(3787/31250)⟩⟩, .regular ⟨.polynomial 9,[2, 41, 15, 50, 22, 42, 8],⟨areaIndex (2,5,8),true,(119291/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[45, 5, 38, 33, 44, 26, 14],⟨areaIndex (3,8,9),true,(28059/250000)⟩⟩, .regular ⟨.polynomial 11,[31, 44, 46, 29, 2, 22, 16],⟨areaIndex (4,5,8),true,(28287/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(28287/250000)⟩, ⟨areaIndex (3,8,9),true,(28059/250000)⟩, ⟨areaIndex (2,5,8),true,(119291/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(3787/31250)⟩, ⟨areaIndex (4,5,8),true,(25661/250000)⟩, ⟨areaIndex (2,5,7),true,(105223/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(108159/1000000)⟩, ⟨areaIndex (2,4,9),true,(108503/1000000)⟩, ⟨areaIndex (0,2,8),true,(114959/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(695577/1000000)⟩, ⟨areaIndex (2,4,8),false,(695577/1000000)⟩, ⟨areaIndex (0,4,7),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[53, 18, 28, 43, 44, 5, 9],⟨areaIndex (0,2,8),true,(901/6250)⟩⟩, .regular ⟨.polynomial 13,[18, 0, 48],⟨areaIndex (2,3,8),false,(662183/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[49, 42, 3],⟨areaIndex (0,3,9),true,(74559/250000)⟩⟩, .regular ⟨.polynomial 15,[3, 22, 21],⟨areaIndex (4,5,7),true,(74787/250000)⟩⟩,
   .regular ⟨.polynomial 16,[43],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 17,[28],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 18,[36],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[24, 39, 54, 6, 52, 37, 30],⟨areaIndex (4,5,8),true,(38787/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[24, 36, 52, 7, 5, 39, 29],⟨areaIndex (3,8,9),true,(2468/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[24, 33, 50, 15, 57, 44, 30],⟨areaIndex (3,4,7),true,(97433/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[8, 30, 35, 43, 44, 12],⟨areaIndex (2,5,7),true,(57111/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[23, 7, 0, 40, 23],⟨areaIndex (4,5,7),false,(134871/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(134871/200000)⟩, ⟨areaIndex (2,5,7),true,(57111/500000)⟩, ⟨areaIndex (3,4,7),true,(97433/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(2468/15625)⟩, ⟨areaIndex (4,5,8),true,(38787/250000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (4,5,7),true,(74787/250000)⟩,
   ⟨areaIndex (0,3,9),true,(74559/250000)⟩, ⟨areaIndex (2,3,8),false,(662183/1000000)⟩, ⟨areaIndex (0,2,8),true,(901/6250)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,2,4, true⟩,[24, 4, 14, 40, 24],⟨areaIndex (2,4,8),false,(303569/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[0, 32, 38, 42, 66, 12],⟨areaIndex (0,2,7),true,(128387/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[1, 33, 39, 43, 44, 16],⟨areaIndex (2,5,7),true,(62289/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[3, 33, 34, 7, 68, 67, 1],⟨areaIndex (0,2,8),true,(7361/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[4, 34, 35, 8, 46, 1],⟨areaIndex (2,5,8),true,(12437/100000)⟩⟩, .regular ⟨.polynomial 0,[33, 3, 46],⟨areaIndex (0,4,7),false,(66019/100000)⟩⟩,
   .regular ⟨.polynomial 19,[4, 59, 42],⟨areaIndex (0,2,9),true,(314387/1000000)⟩⟩, .regular ⟨.polynomial 20,[66, 59, 10],⟨areaIndex (0,3,9),true,(21497/62500)⟩⟩,
   .regular ⟨.polynomial 21,[32, 3, 12],⟨areaIndex (2,4,8),false,(602059/1000000)⟩⟩, .regular ⟨.polynomial 6,[51, 46, 50, 4, 0],⟨areaIndex (2,5,7),true,(126413/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[77, 52, 67, 17, 35],⟨areaIndex (0,2,5),true,(25661/250000)⟩⟩, .regular ⟨.polynomial 9,[1, 67, 41, 76, 48, 68, 5],⟨areaIndex (2,5,8),true,(128671/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(128671/1000000)⟩, ⟨areaIndex (0,2,5),true,(25661/250000)⟩, ⟨areaIndex (2,5,7),true,(126413/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(602059/1000000)⟩, ⟨areaIndex (0,3,9),true,(21497/62500)⟩, ⟨areaIndex (0,2,9),true,(314387/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(66019/100000)⟩, ⟨areaIndex (2,5,8),true,(12437/100000)⟩, ⟨areaIndex (0,2,8),true,(7361/40000)⟩,
   ⟨areaIndex (2,5,7),true,(62289/500000)⟩, ⟨areaIndex (0,2,7),true,(128387/1000000)⟩, ⟨areaIndex (2,4,8),false,(303569/500000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 23,[59, 66, 47, 8, 54, 71, 18],⟨areaIndex (0,4,8),true,(102171/1000000)⟩⟩, .regular ⟨.polynomial 24,[58, 65, 50, 5, 57, 66, 40],⟨areaIndex (3,7,8),true,(95941/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[57, 1, 6, 54, 7, 48, 43],⟨areaIndex (4,8,9),true,(74889/500000)⟩⟩, .regular ⟨.polynomial 26,[2, 67, 0],⟨areaIndex (0,4,9),true,(344949/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[61, 53, 2],⟨areaIndex (2,3,8),true,(281941/1000000)⟩⟩, .regular ⟨.polynomial 28,[41, 58, 7],⟨areaIndex (4,5,7),false,(165541/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,2,4, true⟩,[47, 1, 77, 14, 46, 65],⟨areaIndex (2,4,8),false,(585793/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[47, 59, 6, 15, 11, 62, 52],⟨areaIndex (3,8,9),true,(8621/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[1, 51, 57, 61, 85, 16],⟨areaIndex (0,2,7),true,(69697/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[3, 51, 52, 25, 86, 10, 0],⟨areaIndex (0,2,8),true,(194309/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[50, 1, 63],⟨areaIndex (0,4,7),false,(649183/1000000)⟩⟩, .regular ⟨.polynomial 1,[51, 1, 10],⟨areaIndex (2,4,8),false,(585097/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(585097/1000000)⟩, ⟨areaIndex (0,4,7),false,(649183/1000000)⟩, ⟨areaIndex (0,2,8),true,(194309/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(69697/500000)⟩, ⟨areaIndex (3,8,9),true,(8621/50000)⟩, ⟨areaIndex (2,4,8),false,(585793/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(165541/250000)⟩, ⟨areaIndex (2,3,8),true,(281941/1000000)⟩, ⟨areaIndex (0,4,9),true,(344949/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(74889/500000)⟩, ⟨areaIndex (3,7,8),true,(95941/1000000)⟩, ⟨areaIndex (0,4,8),true,(102171/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 19,[3, 77, 60],⟨areaIndex (0,2,9),true,(162697/500000)⟩⟩, .regular ⟨.polynomial 20,[84, 77, 5],⟨areaIndex (0,3,9),true,(17921/50000)⟩⟩,
   .regular ⟨.polynomial 6,[68, 63, 67, 14, 2],⟨areaIndex (2,5,7),true,(130761/1000000)⟩⟩, .regular ⟨.polynomial 9,[0, 14, 57, 92, 64, 84, 4],⟨areaIndex (2,5,8),true,(66661/500000)⟩⟩,
   .regular ⟨.polynomial 23,[75, 82, 63, 6, 70, 87, 34],⟨areaIndex (0,4,8),true,(51613/500000)⟩⟩, .regular ⟨.polynomial 24,[74, 81, 66, 3, 12, 82, 56],⟨areaIndex (3,7,8),true,(49137/500000)⟩⟩,
   .regular ⟨.polynomial 29,[71, 82, 67, 14, 70, 83, 57],⟨areaIndex (4,7,8),true,(3843/40000)⟩⟩, .regular ⟨.polynomial 25,[74, 2, 5, 71, 6, 65, 60],⟨areaIndex (4,8,9),true,(77757/500000)⟩⟩,
   .regular ⟨.polynomial 30,[97, 62, 89, 69, 21, 1, 56],⟨areaIndex (0,7,8),true,(94209/1000000)⟩⟩, .regular ⟨.polynomial 26,[4, 85, 1],⟨areaIndex (0,4,9),true,(17587/50000)⟩⟩,
   .regular ⟨.polynomial 27,[79, 71, 4],⟨areaIndex (2,3,8),true,(142137/500000)⟩⟩, .regular ⟨.polynomial 28,[59, 76, 8],⟨areaIndex (4,5,7),false,(82227/125000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(82227/125000)⟩, ⟨areaIndex (2,3,8),true,(142137/500000)⟩, ⟨areaIndex (0,4,9),true,(17587/50000)⟩,
   ⟨areaIndex (0,7,8),true,(94209/1000000)⟩, ⟨areaIndex (4,8,9),true,(77757/500000)⟩, ⟨areaIndex (4,7,8),true,(3843/40000)⟩,
   ⟨areaIndex (3,7,8),true,(49137/500000)⟩, ⟨areaIndex (0,4,8),true,(51613/500000)⟩, ⟨areaIndex (2,5,8),true,(66661/500000)⟩,
   ⟨areaIndex (2,5,7),true,(130761/1000000)⟩, ⟨areaIndex (0,3,9),true,(17921/50000)⟩, ⟨areaIndex (0,2,9),true,(162697/500000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 31,[77, 73, 5],⟨areaIndex (2,4,8),true,(11283/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,4, true⟩,[66, 2, 96, 15, 65, 84],⟨areaIndex (2,4,8),false,(287179/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[66, 1, 9, 16, 12, 81, 71],⟨areaIndex (3,8,9),true,(7117/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[1, 8, 76, 80, 104, 17],⟨areaIndex (0,2,7),true,(71917/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[2, 9, 77, 81, 82, 12],⟨areaIndex (2,5,7),true,(133959/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[5, 71, 10, 45, 106, 30, 1],⟨areaIndex (0,2,8),true,(97981/500000)⟩⟩,
   .regular ⟨.polynomial 32,[9, 79],⟨areaIndex (0,2,4),true,(694059/1000000)⟩⟩, .regular ⟨.polynomial 0,[71, 3, 84],⟨areaIndex (0,4,7),false,(644743/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[4, 97, 80],⟨areaIndex (0,2,9),true,(164917/500000)⟩⟩, .regular ⟨.polynomial 20,[104, 97, 6],⟨areaIndex (0,3,9),true,(14557/40000)⟩⟩,
   .regular ⟨.polynomial 2,[70, 87, 5],⟨areaIndex (4,5,7),false,(327309/500000)⟩⟩, .regular ⟨.polynomial 9,[6, 18, 77, 4, 84, 104, 3],⟨areaIndex (2,5,8),true,(5399/40000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(5399/40000)⟩, ⟨areaIndex (4,5,7),false,(327309/500000)⟩, ⟨areaIndex (0,3,9),true,(14557/40000)⟩,
   ⟨areaIndex (0,2,9),true,(164917/500000)⟩, ⟨areaIndex (0,4,7),false,(644743/1000000)⟩, ⟨areaIndex (0,2,4),true,(694059/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(97981/500000)⟩, ⟨areaIndex (2,5,7),true,(133959/1000000)⟩, ⟨areaIndex (0,2,7),true,(71917/500000)⟩,
   ⟨areaIndex (3,8,9),true,(7117/40000)⟩, ⟨areaIndex (2,4,8),false,(287179/500000)⟩, ⟨areaIndex (2,4,8),true,(11283/40000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 23,[95, 102, 83, 6, 90, 107, 54],⟨areaIndex (0,4,8),true,(20679/200000)⟩⟩, .regular ⟨.polynomial 24,[94, 101, 86, 3, 14, 102, 76],⟨areaIndex (3,7,8),true,(24831/250000)⟩⟩,
   .regular ⟨.polynomial 29,[91, 102, 87, 16, 13, 103, 77],⟨areaIndex (4,7,8),true,(97397/1000000)⟩⟩, .regular ⟨.polynomial 25,[94, 2, 5, 14, 6, 85, 80],⟨areaIndex (4,8,9),true,(158943/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[9, 82, 109, 89, 41, 1, 76],⟨areaIndex (0,7,8),true,(94369/1000000)⟩⟩, .regular ⟨.polynomial 26,[4, 105, 1],⟨areaIndex (0,4,9),true,(177669/500000)⟩⟩,
   .regular ⟨.polynomial 27,[99, 91, 4],⟨areaIndex (2,3,8),true,(71331/250000)⟩⟩, .regular ⟨.polynomial 31,[96, 92, 4],⟨areaIndex (2,4,8),true,(283397/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,2,4, true⟩,[85, 1, 115, 14, 84, 103],⟨areaIndex (2,4,8),false,(14313/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[85, 1, 8, 15, 11, 100, 90],⟨areaIndex (3,8,9),true,(180093/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[1, 7, 95, 99, 15, 16],⟨areaIndex (0,2,7),true,(72287/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[2, 8, 96, 100, 101, 11],⟨areaIndex (2,5,7),true,(67329/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(67329/500000)⟩, ⟨areaIndex (0,2,7),true,(72287/500000)⟩, ⟨areaIndex (3,8,9),true,(180093/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(14313/25000)⟩, ⟨areaIndex (2,4,8),true,(283397/1000000)⟩, ⟨areaIndex (2,3,8),true,(71331/250000)⟩,
   ⟨areaIndex (0,4,9),true,(177669/500000)⟩, ⟨areaIndex (0,7,8),true,(94369/1000000)⟩, ⟨areaIndex (4,8,9),true,(158943/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(97397/1000000)⟩, ⟨areaIndex (3,7,8),true,(24831/250000)⟩, ⟨areaIndex (0,4,8),true,(20679/200000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[13, 90, 9, 64, 17, 49, 1],⟨areaIndex (0,2,8),true,(98301/500000)⟩⟩, .regular ⟨.polynomial 32,[8, 98],⟨areaIndex (0,2,4),true,(694219/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[90, 3, 103],⟨areaIndex (0,4,7),false,(644003/1000000)⟩⟩, .regular ⟨.polynomial 19,[4, 116, 99],⟨areaIndex (0,2,9),true,(165287/500000)⟩⟩,
   .regular ⟨.polynomial 20,[123, 116, 6],⟨areaIndex (0,3,9),true,(366093/1000000)⟩⟩, .regular ⟨.polynomial 2,[89, 106, 5],⟨areaIndex (4,5,7),false,(653919/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[6, 17, 96, 4, 103, 123, 3],⟨areaIndex (2,5,8),true,(135301/1000000)⟩⟩, .regular ⟨.polynomial 23,[114, 121, 102, 6, 109, 126, 73],⟨areaIndex (0,4,8),true,(103461/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[113, 120, 105, 3, 13, 121, 95],⟨areaIndex (3,7,8),true,(24939/250000)⟩⟩, .regular ⟨.polynomial 29,[110, 121, 106, 15, 13, 122, 96],⟨areaIndex (4,7,8),true,(12257/125000)⟩⟩,
   .regular ⟨.polynomial 25,[113, 2, 5, 14, 6, 104, 99],⟨areaIndex (4,8,9),true,(40061/250000)⟩⟩, .regular ⟨.polynomial 30,[9, 101, 128, 108, 60, 1, 95],⟨areaIndex (0,7,8),true,(47231/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(47231/500000)⟩, ⟨areaIndex (4,8,9),true,(40061/250000)⟩, ⟨areaIndex (4,7,8),true,(12257/125000)⟩,
   ⟨areaIndex (3,7,8),true,(24939/250000)⟩, ⟨areaIndex (0,4,8),true,(103461/1000000)⟩, ⟨areaIndex (2,5,8),true,(135301/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(653919/1000000)⟩, ⟨areaIndex (0,3,9),true,(366093/1000000)⟩, ⟨areaIndex (0,2,9),true,(165287/500000)⟩,
   ⟨areaIndex (0,4,7),false,(644003/1000000)⟩, ⟨areaIndex (0,2,4),true,(694219/1000000)⟩, ⟨areaIndex (0,2,8),true,(98301/500000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 26,[4, 124, 1],⟨areaIndex (0,4,9),true,(71341/200000)⟩⟩, .regular ⟨.polynomial 27,[118, 110, 4],⟨areaIndex (2,3,8),true,(71439/250000)⟩⟩,
   .regular ⟨.polynomial 31,[115, 111, 4],⟨areaIndex (2,4,8),true,(35507/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,4, true⟩,[104, 1, 134, 14, 103, 122],⟨areaIndex (2,4,8),false,(17869/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[104, 1, 8, 15, 11, 119, 109],⟨areaIndex (3,8,9),true,(90497/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[1, 7, 114, 118, 15, 16],⟨areaIndex (0,2,7),true,(36221/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[2, 8, 115, 119, 120, 11],⟨areaIndex (2,5,7),true,(134879/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[13, 109, 9, 83, 17, 68, 1],⟨areaIndex (0,2,8),true,(196799/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[8, 117],⟨areaIndex (0,2,4),true,(86789/125000)⟩⟩, .regular ⟨.polynomial 0,[109, 3, 122],⟨areaIndex (0,4,7),false,(643693/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[4, 135, 118],⟨areaIndex (0,2,9),true,(82721/250000)⟩⟩, .regular ⟨.polynomial 20,[142, 135, 6],⟨areaIndex (0,3,9),true,(183497/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(183497/500000)⟩, ⟨areaIndex (0,2,9),true,(82721/250000)⟩, ⟨areaIndex (0,4,7),false,(643693/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(86789/125000)⟩, ⟨areaIndex (0,2,8),true,(196799/1000000)⟩, ⟨areaIndex (2,5,7),true,(134879/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(36221/250000)⟩, ⟨areaIndex (3,8,9),true,(90497/500000)⟩, ⟨areaIndex (2,4,8),false,(17869/31250)⟩,
   ⟨areaIndex (2,4,8),true,(35507/125000)⟩, ⟨areaIndex (2,3,8),true,(71439/250000)⟩, ⟨areaIndex (0,4,9),true,(71341/200000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 2,[108, 125, 5],⟨areaIndex (4,5,7),false,(326849/500000)⟩⟩, .regular ⟨.polynomial 9,[6, 17, 115, 4, 122, 142, 3],⟨areaIndex (2,5,8),true,(135429/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[133, 140, 121, 6, 128, 145, 92],⟨areaIndex (0,4,8),true,(103481/1000000)⟩⟩, .regular ⟨.polynomial 24,[132, 139, 124, 3, 13, 140, 114],⟨areaIndex (3,7,8),true,(49967/500000)⟩⟩,
   .regular ⟨.polynomial 29,[129, 140, 125, 15, 13, 141, 115],⟨areaIndex (4,7,8),true,(12291/125000)⟩⟩, .regular ⟨.polynomial 25,[132, 2, 5, 14, 6, 123, 118],⟨areaIndex (4,8,9),true,(160831/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[9, 120, 147, 127, 79, 1, 114],⟨areaIndex (0,7,8),true,(11813/125000)⟩⟩, .regular ⟨.polynomial 26,[4, 143, 1],⟨areaIndex (0,4,9),true,(5583/15625)⟩⟩,
   .regular ⟨.polynomial 27,[137, 129, 4],⟨areaIndex (2,3,8),true,(142967/500000)⟩⟩, .regular ⟨.polynomial 31,[134, 130, 4],⟨areaIndex (2,4,8),true,(35541/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,2,4, true⟩,[123, 1, 153, 14, 122, 141],⟨areaIndex (2,4,8),false,(571589/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[123, 1, 8, 15, 11, 138, 128],⟨areaIndex (3,8,9),true,(181369/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(181369/1000000)⟩, ⟨areaIndex (2,4,8),false,(571589/1000000)⟩, ⟨areaIndex (2,4,8),true,(35541/125000)⟩,
   ⟨areaIndex (2,3,8),true,(142967/500000)⟩, ⟨areaIndex (0,4,9),true,(5583/15625)⟩, ⟨areaIndex (0,7,8),true,(11813/125000)⟩,
   ⟨areaIndex (4,8,9),true,(160831/1000000)⟩, ⟨areaIndex (4,7,8),true,(12291/125000)⟩, ⟨areaIndex (3,7,8),true,(49967/500000)⟩,
   ⟨areaIndex (0,4,8),true,(103481/1000000)⟩, ⟨areaIndex (2,5,8),true,(135429/1000000)⟩, ⟨areaIndex (4,5,7),false,(326849/500000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[1, 7, 133, 137, 15, 16],⟨areaIndex (0,2,7),true,(144987/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[2, 8, 134, 138, 139, 11],⟨areaIndex (2,5,7),true,(134951/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[13, 128, 9, 102, 17, 87, 1],⟨areaIndex (0,2,8),true,(49217/250000)⟩⟩, .regular ⟨.polynomial 32,[8, 136],⟨areaIndex (0,2,4),true,(347177/500000)⟩⟩,
   .regular ⟨.polynomial 0,[128, 3, 141],⟨areaIndex (0,4,7),false,(64359/100000)⟩⟩, .regular ⟨.polynomial 19,[4, 154, 137],⟨areaIndex (0,2,9),true,(330987/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[161, 154, 6],⟨areaIndex (0,3,9),true,(367369/1000000)⟩⟩, .regular ⟨.polynomial 2,[127, 144, 5],⟨areaIndex (4,5,7),false,(326813/500000)⟩⟩,
   .regular ⟨.polynomial 9,[6, 17, 134, 4, 141, 161, 3],⟨areaIndex (2,5,8),true,(8467/62500)⟩⟩, .regular ⟨.polynomial 23,[152, 159, 140, 6, 147, 164, 111],⟨areaIndex (0,4,8),true,(1617/15625)⟩⟩,
   .regular ⟨.polynomial 24,[151, 158, 143, 3, 13, 159, 133],⟨areaIndex (3,7,8),true,(12501/125000)⟩⟩, .regular ⟨.polynomial 29,[148, 159, 144, 15, 13, 160, 134],⟨areaIndex (4,7,8),true,(19689/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(19689/200000)⟩, ⟨areaIndex (3,7,8),true,(12501/125000)⟩, ⟨areaIndex (0,4,8),true,(1617/15625)⟩,
   ⟨areaIndex (2,5,8),true,(8467/62500)⟩, ⟨areaIndex (4,5,7),false,(326813/500000)⟩, ⟨areaIndex (0,3,9),true,(367369/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(330987/1000000)⟩, ⟨areaIndex (0,4,7),false,(64359/100000)⟩, ⟨areaIndex (0,2,4),true,(347177/500000)⟩,
   ⟨areaIndex (0,2,8),true,(49217/250000)⟩, ⟨areaIndex (2,5,7),true,(134951/1000000)⟩, ⟨areaIndex (0,2,7),true,(144987/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 25,[151, 2, 5, 14, 6, 142, 137],⟨areaIndex (4,8,9),true,(10067/62500)⟩⟩, .regular ⟨.polynomial 30,[9, 139, 166, 146, 98, 1, 133],⟨areaIndex (0,7,8),true,(47261/500000)⟩⟩,
   .regular ⟨.polynomial 26,[4, 162, 1],⟨areaIndex (0,4,9),true,(8939/25000)⟩⟩, .regular ⟨.polynomial 27,[156, 148, 4],⟨areaIndex (2,3,8),true,(35751/125000)⟩⟩,
   .regular ⟨.polynomial 31,[153, 149, 4],⟨areaIndex (2,4,8),true,(56889/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,4, true⟩,[142, 1, 172, 14, 141, 160],⟨areaIndex (2,4,8),false,(71439/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[142, 1, 8, 15, 11, 157, 147],⟨areaIndex (3,8,9),true,(90763/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[1, 7, 152, 156, 15, 16],⟨areaIndex (0,2,7),true,(5801/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[2, 8, 153, 157, 158, 11],⟨areaIndex (2,5,7),true,(2109/15625)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[13, 147, 9, 121, 17, 106, 1],⟨areaIndex (0,2,8),true,(98447/500000)⟩⟩,
   .regular ⟨.polynomial 32,[8, 155],⟨areaIndex (0,2,4),true,(173593/250000)⟩⟩, .regular ⟨.polynomial 0,[147, 3, 160],⟨areaIndex (0,4,7),false,(20111/31250)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(20111/31250)⟩, ⟨areaIndex (0,2,4),true,(173593/250000)⟩, ⟨areaIndex (0,2,8),true,(98447/500000)⟩,
   ⟨areaIndex (2,5,7),true,(2109/15625)⟩, ⟨areaIndex (0,2,7),true,(5801/40000)⟩, ⟨areaIndex (3,8,9),true,(90763/500000)⟩,
   ⟨areaIndex (2,4,8),false,(71439/125000)⟩, ⟨areaIndex (2,4,8),true,(56889/200000)⟩, ⟨areaIndex (2,3,8),true,(35751/125000)⟩,
   ⟨areaIndex (0,4,9),true,(8939/25000)⟩, ⟨areaIndex (0,7,8),true,(47261/500000)⟩, ⟨areaIndex (4,8,9),true,(10067/62500)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 19,[4, 173, 156],⟨areaIndex (0,2,9),true,(13241/40000)⟩⟩, .regular ⟨.polynomial 20,[180, 173, 6],⟨areaIndex (0,3,9),true,(183763/500000)⟩⟩,
   .regular ⟨.polynomial 2,[146, 163, 5],⟨areaIndex (4,5,7),false,(653601/1000000)⟩⟩, .regular ⟨.polynomial 9,[6, 17, 153, 4, 160, 180, 3],⟨areaIndex (2,5,8),true,(2117/15625)⟩⟩,
   .regular ⟨.polynomial 23,[171, 178, 159, 6, 166, 183, 130],⟨areaIndex (0,4,8),true,(103491/1000000)⟩⟩, .regular ⟨.polynomial 24,[170, 177, 162, 3, 13, 178, 152],⟨areaIndex (3,7,8),true,(100039/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[167, 178, 163, 15, 13, 179, 153],⟨areaIndex (4,7,8),true,(49247/500000)⟩⟩, .regular ⟨.polynomial 25,[170, 2, 5, 14, 6, 161, 156],⟨areaIndex (4,8,9),true,(80587/500000)⟩⟩,
   .regular ⟨.polynomial 30,[9, 158, 185, 165, 117, 1, 152],⟨areaIndex (0,7,8),true,(94529/1000000)⟩⟩, .regular ⟨.polynomial 26,[4, 181, 1],⟨areaIndex (0,4,9),true,(71533/200000)⟩⟩,
   .regular ⟨.polynomial 27,[175, 167, 4],⟨areaIndex (2,3,8),true,(286039/1000000)⟩⟩, .regular ⟨.polynomial 31,[172, 168, 4],⟨areaIndex (2,4,8),true,(142247/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(142247/500000)⟩, ⟨areaIndex (2,3,8),true,(286039/1000000)⟩, ⟨areaIndex (0,4,9),true,(71533/200000)⟩,
   ⟨areaIndex (0,7,8),true,(94529/1000000)⟩, ⟨areaIndex (4,8,9),true,(80587/500000)⟩, ⟨areaIndex (4,7,8),true,(49247/500000)⟩,
   ⟨areaIndex (3,7,8),true,(100039/1000000)⟩, ⟨areaIndex (0,4,8),true,(103491/1000000)⟩, ⟨areaIndex (2,5,8),true,(2117/15625)⟩,
   ⟨areaIndex (4,5,7),false,(653601/1000000)⟩, ⟨areaIndex (0,3,9),true,(183763/500000)⟩, ⟨areaIndex (0,2,9),true,(13241/40000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 8,2,4, true⟩,[161, 1, 191, 14, 160, 179],⟨areaIndex (2,4,8),false,(571483/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[161, 1, 8, 15, 11, 176, 166],⟨areaIndex (3,8,9),true,(22699/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[1, 7, 171, 175, 15, 16],⟨areaIndex (0,2,7),true,(145039/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,5, true⟩,[2, 8, 172, 176, 124, 192, 189],⟨areaIndex (0,5,7),true,(47331/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[3, 9, 173, 177, 178, 12],⟨areaIndex (2,5,7),true,(67493/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[14, 167, 10, 141, 18, 126, 2],⟨areaIndex (0,2,8),true,(196903/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[9, 175],⟨areaIndex (0,2,4),true,(694379/1000000)⟩⟩, .regular ⟨.polynomial 0,[167, 4, 180],⟨areaIndex (0,4,7),false,(321769/500000)⟩⟩,
   .regular ⟨.polynomial 19,[5, 193, 176],⟨areaIndex (0,2,9),true,(331039/1000000)⟩⟩, .regular ⟨.polynomial 20,[200, 193, 7],⟨areaIndex (0,3,9),true,(45949/125000)⟩⟩,
   .regular ⟨.polynomial 2,[166, 183, 5],⟨areaIndex (4,5,7),false,(653591/1000000)⟩⟩, .regular ⟨.polynomial 9,[6, 18, 173, 4, 180, 200, 3],⟨areaIndex (2,5,8),true,(67747/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(67747/500000)⟩, ⟨areaIndex (4,5,7),false,(653591/1000000)⟩, ⟨areaIndex (0,3,9),true,(45949/125000)⟩,
   ⟨areaIndex (0,2,9),true,(331039/1000000)⟩, ⟨areaIndex (0,4,7),false,(321769/500000)⟩, ⟨areaIndex (0,2,4),true,(694379/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(196903/1000000)⟩, ⟨areaIndex (2,5,7),true,(67493/500000)⟩, ⟨areaIndex (0,5,7),true,(47331/500000)⟩,
   ⟨areaIndex (0,2,7),true,(145039/1000000)⟩, ⟨areaIndex (3,8,9),true,(22699/125000)⟩, ⟨areaIndex (2,4,8),false,(571483/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 23,[191, 198, 179, 6, 186, 203, 150],⟨areaIndex (0,4,8),true,(25873/250000)⟩⟩, .regular ⟨.polynomial 24,[190, 197, 182, 3, 14, 198, 172],⟨areaIndex (3,7,8),true,(25013/250000)⟩⟩,
   .regular ⟨.polynomial 29,[187, 198, 183, 16, 14, 199, 173],⟨areaIndex (4,7,8),true,(19703/200000)⟩⟩, .regular ⟨.polynomial 33,[196, 10, 149, 154, 195, 189, 153],⟨areaIndex (1,4,7),true,(122793/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[191, 3, 6, 16, 7, 182, 177],⟨areaIndex (4,8,9),true,(2519/15625)⟩⟩, .regular ⟨.polynomial 30,[10, 179, 206, 186, 138, 2, 173],⟨areaIndex (0,7,8),true,(94533/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[5, 202, 1],⟨areaIndex (0,4,9),true,(89427/250000)⟩⟩, .regular ⟨.polynomial 34,[201, 3, 192],⟨areaIndex (1,2,4),true,(308793/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[197, 189, 6],⟨areaIndex (2,3,8),true,(71513/250000)⟩⟩, .regular ⟨.polynomial 31,[194, 190, 6],⟨areaIndex (2,4,8),true,(56903/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,2,4, true⟩,[183, 1, 213, 16, 182, 201],⟨areaIndex (2,4,8),false,(571473/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[183, 1, 10, 17, 13, 198, 188],⟨areaIndex (3,8,9),true,(9081/50000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(9081/50000)⟩, ⟨areaIndex (2,4,8),false,(571473/1000000)⟩, ⟨areaIndex (2,4,8),true,(56903/200000)⟩,
   ⟨areaIndex (2,3,8),true,(71513/250000)⟩, ⟨areaIndex (1,2,4),true,(308793/1000000)⟩, ⟨areaIndex (0,4,9),true,(89427/250000)⟩,
   ⟨areaIndex (0,7,8),true,(94533/1000000)⟩, ⟨areaIndex (4,8,9),true,(2519/15625)⟩, ⟨areaIndex (1,4,7),true,(122793/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(19703/200000)⟩, ⟨areaIndex (3,7,8),true,(25013/250000)⟩, ⟨areaIndex (0,4,8),true,(25873/250000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[1, 9, 193, 197, 17, 18],⟨areaIndex (0,2,7),true,(36261/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[2, 10, 194, 198, 199, 13],⟨areaIndex (2,5,7),true,(134989/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[15, 188, 11, 162, 19, 147, 1],⟨areaIndex (0,2,8),true,(196907/1000000)⟩⟩, .regular ⟨.polynomial 35,[9, 196],⟨areaIndex (0,2,3),true,(694383/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[10, 197],⟨areaIndex (0,2,4),true,(694383/1000000)⟩⟩, .regular ⟨.polynomial 20,[220, 213, 5],⟨areaIndex (0,3,9),true,(18381/50000)⟩⟩,
   .regular ⟨.polynomial 2,[186, 203, 4],⟨areaIndex (4,5,7),false,(163397/250000)⟩⟩, .regular ⟨.polynomial 24,[208, 215, 200, 1, 10, 216, 190],⟨areaIndex (3,7,8),true,(50029/500000)⟩⟩,
   .regular ⟨.polynomial 29,[205, 216, 201, 13, 10, 217, 191],⟨areaIndex (4,7,8),true,(24631/250000)⟩⟩, .regular ⟨.polynomial 30,[4, 195, 222, 202, 154, 0, 189],⟨areaIndex (0,7,8),true,(47267/500000)⟩⟩,
   .regular ⟨.polynomial 36,[225, 0, 2],⟨areaIndex (0,3,7),true,(35949/125000)⟩⟩, .regular ⟨.polynomial 27,[212, 204, 3],⟨areaIndex (2,3,8),true,(143029/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(143029/500000)⟩, ⟨areaIndex (0,3,7),true,(35949/125000)⟩, ⟨areaIndex (0,7,8),true,(47267/500000)⟩,
   ⟨areaIndex (4,7,8),true,(24631/250000)⟩, ⟨areaIndex (3,7,8),true,(50029/500000)⟩, ⟨areaIndex (4,5,7),false,(163397/250000)⟩,
   ⟨areaIndex (0,3,9),true,(18381/50000)⟩, ⟨areaIndex (0,2,4),true,(694383/1000000)⟩, ⟨areaIndex (0,2,3),true,(694383/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(196907/1000000)⟩, ⟨areaIndex (2,5,7),true,(134989/1000000)⟩, ⟨areaIndex (0,2,7),true,(36261/250000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 31,[209, 205, 3],⟨areaIndex (2,4,8),true,(71131/250000)⟩⟩, .regular ⟨.polynomial 15,[173, 4, 199],⟨areaIndex (4,5,7),true,(21667/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,2,4, true⟩,[199, 2, 229, 11, 198, 217],⟨areaIndex (2,4,8),false,(571469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[199, 2, 26, 12, 9, 214, 204],⟨areaIndex (3,8,9),true,(2838/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[1, 7, 209, 213, 11, 13],⟨areaIndex (0,2,7),true,(145047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[10, 203, 8, 177, 12, 162, 0],⟨areaIndex (0,2,8),true,(49227/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[11, 204, 9, 178, 22, 181, 224],⟨areaIndex (1,2,8),true,(151743/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(151743/1000000)⟩, ⟨areaIndex (0,2,8),true,(49227/250000)⟩, ⟨areaIndex (0,2,7),true,(145047/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(2838/15625)⟩, ⟨areaIndex (2,4,8),false,(571469/1000000)⟩, ⟨areaIndex (4,5,7),true,(21667/62500)⟩,
   ⟨areaIndex (2,4,8),true,(71131/250000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(694383/1000000)⟩, ⟨areaIndex (0,2,8),true,(49227/250000)⟩,
   ⟨areaIndex (0,3,7),true,(35949/125000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(18381/50000)⟩,
   ⟨areaIndex (0,5,7),true,(47331/500000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (1,2,4),true,(308793/1000000)⟩, ⟨areaIndex (1,2,8),true,(151743/1000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(71131/250000)⟩,
   ⟨areaIndex (3,8,9),true,(2838/15625)⟩, ⟨areaIndex (4,5,7),true,(21667/62500)⟩]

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
  have hsub : exported.all (state16.contains) = true := by decide +kernel
  intro e he
  exact hb17 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmmmppStage0
