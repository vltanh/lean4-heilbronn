module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmmmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmmmmpStage0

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
   Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (0,4,8) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (3,5,8) true,
   Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,9),false,(123580509/250000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (2,3,4),false,(173907727/200000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩,
   ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(179868435341/200000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(20131564659/200000000000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(279/1000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (123580509/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (241351/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (173907727/200000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (20131564659/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,2,3) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,3,5) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨7,0,2,3,4⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨8,0,2,3,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 0 3 2 5 7 8

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 5 7 0 2 3 8

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .affine (0,2,3,7)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (0,2,4,8)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (0,3,8,9)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (2,3,4,7)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (2,4,5,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def terms15 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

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

def relation18 : Relation := .fan (0,2,4) 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .fan (0,3,9) 8

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .fan (2,3,4) 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (2,4,5) 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (4,5,7) 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .plucker ⟨3,0,2,4,5⟩

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (0,3,4,8)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .fan (3,5,7) 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 2 4 3 5 7 8

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (2,3,7,8)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (0,3,7,8)

def clause30 : Clause := [(relation30.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   clause15_holds S hs,
   clause16_holds S hs,
   clause17_holds S hs,
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[8, 40, 28],⟨areaIndex (0,2,7),false,(527343/1000000)⟩⟩, .regular ⟨.polynomial 0,[9, 44, 29],⟨areaIndex (0,3,7),false,(713343/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[10, 41, 29],⟨areaIndex (0,2,8),false,(527343/1000000)⟩⟩, .regular ⟨.polynomial 2,[4, 31, 25],⟨areaIndex (3,5,7),false,(194851/250000)⟩⟩,
   .regular ⟨.polynomial 3,[50, 28, 49, 32, 6],⟨areaIndex (0,2,7),true,(20813/200000)⟩⟩, .regular ⟨.polynomial 4,[34, 29, 33, 30, 7],⟨areaIndex (2,5,7),true,(20813/200000)⟩⟩,
   .regular ⟨.polynomial 5,[47, 33, 45, 35, 14],⟨areaIndex (3,5,8),true,(12577/125000)⟩⟩, .regular ⟨.polynomial 6,[47, 31, 44, 35, 6],⟨areaIndex (3,4,7),true,(49203/500000)⟩⟩,
   .regular ⟨.polynomial 7,[47, 27, 41, 35, 5],⟨areaIndex (3,8,9),true,(49203/500000)⟩⟩, .regular ⟨.polynomial 8,[3, 48, 19, 55, 30, 50, 7],⟨areaIndex (2,5,8),true,(116169/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[56, 20, 37, 45, 49, 4, 6],⟨areaIndex (0,2,8),true,(128517/1000000)⟩⟩, .regular ⟨.polynomial 10,[19, 6, 39],⟨areaIndex (0,3,7),false,(351139/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(351139/500000)⟩, ⟨areaIndex (0,2,8),true,(128517/1000000)⟩, ⟨areaIndex (2,5,8),true,(116169/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(49203/500000)⟩, ⟨areaIndex (3,4,7),true,(49203/500000)⟩, ⟨areaIndex (3,5,8),true,(12577/125000)⟩,
   ⟨areaIndex (2,5,7),true,(20813/200000)⟩, ⟨areaIndex (0,2,7),true,(20813/200000)⟩, ⟨areaIndex (3,5,7),false,(194851/250000)⟩,
   ⟨areaIndex (0,2,8),false,(527343/1000000)⟩, ⟨areaIndex (0,3,7),false,(713343/1000000)⟩, ⟨areaIndex (0,2,7),false,(527343/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[1, 48, 35],⟨areaIndex (0,2,4),true,(314517/1000000)⟩⟩, .regular ⟨.polynomial 12,[52, 46, 4],⟨areaIndex (0,3,9),true,(142203/500000)⟩⟩,
   .regular ⟨.polynomial 13,[42, 38, 6],⟨areaIndex (2,3,4),true,(142203/500000)⟩⟩, .regular ⟨.polynomial 14,[38, 5, 27],⟨areaIndex (2,4,5),true,(302169/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[48],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 16,[35],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 16,[47],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 17,[4],⟨areaIndex (2,4,5),false,(357797/500000)⟩⟩,
   .regular ⟨.polynomial 17,[4],⟨areaIndex (2,3,4),false,(697831/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,0,4, false⟩,[29, 49, 61, 16, 28, 26],⟨areaIndex (0,4,7),false,(786627/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[30, 50, 62, 17, 64, 7],⟨areaIndex (3,4,7),true,(98639/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[30, 46, 59, 12, 9, 49, 39],⟨areaIndex (3,8,9),true,(113191/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(113191/1000000)⟩, ⟨areaIndex (3,4,7),true,(98639/1000000)⟩, ⟨areaIndex (0,4,7),false,(786627/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(697831/1000000)⟩, ⟨areaIndex (2,4,5),false,(357797/500000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (2,4,5),true,(302169/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(142203/500000)⟩, ⟨areaIndex (0,3,9),true,(142203/500000)⟩, ⟨areaIndex (0,2,4),true,(314517/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[12, 39, 58, 63, 62, 42, 37],⟨areaIndex (4,5,8),true,(117631/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,2,9, true⟩,[29, 1, 58, 64, 31, 25],⟨areaIndex (2,8,9),false,(588413/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[4, 37, 60, 62, 12, 42, 40],⟨areaIndex (3,8,9),true,(115629/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[6, 4, 51, 55, 73, 14],⟨areaIndex (0,2,7),true,(26881/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[7, 5, 52, 56, 36, 70],⟨areaIndex (0,3,7),false,(646217/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,4, false⟩,[8, 6, 53, 57, 36, 34],⟨areaIndex (0,4,7),false,(759727/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[9, 7, 54, 58, 59, 14],⟨areaIndex (2,5,7),true,(132759/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[10, 8, 55, 59, 10],⟨areaIndex (3,4,7),false,(511831/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[11, 9, 56, 60, 14, 50],⟨areaIndex (3,5,7),false,(326427/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[12, 10, 57, 61, 13, 14],⟨areaIndex (4,5,7),false,(565641/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[8, 43, 54, 55, 19, 51, 50],⟨areaIndex (3,4,7),true,(30813/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 45, 50, 28, 81, 79, 7],⟨areaIndex (0,2,8),true,(92497/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(92497/500000)⟩, ⟨areaIndex (3,4,7),true,(30813/250000)⟩, ⟨areaIndex (4,5,7),false,(565641/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(326427/500000)⟩, ⟨areaIndex (3,4,7),false,(511831/1000000)⟩, ⟨areaIndex (2,5,7),true,(132759/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(759727/1000000)⟩, ⟨areaIndex (0,3,7),false,(646217/1000000)⟩, ⟨areaIndex (0,2,7),true,(26881/200000)⟩,
   ⟨areaIndex (3,8,9),true,(115629/1000000)⟩, ⟨areaIndex (2,8,9),false,(588413/1000000)⟩, ⟨areaIndex (4,5,8),true,(117631/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 46, 51, 29, 65, 5],⟨areaIndex (2,5,8),true,(119321/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,4, false⟩,[3, 47, 48, 12, 75, 7],⟨areaIndex (0,4,8),false,(98923/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[4, 48, 49, 13, 19, 6],⟨areaIndex (3,4,8),false,(393837/1000000)⟩⟩, .regular ⟨.polynomial 18,[3, 75, 62],⟨areaIndex (0,2,4),true,(185497/500000)⟩⟩,
   .regular ⟨.polynomial 19,[79, 73, 13],⟨areaIndex (0,3,9),true,(301629/1000000)⟩⟩, .regular ⟨.polynomial 20,[69, 65, 6],⟨areaIndex (2,3,4),true,(77313/250000)⟩⟩,
   .regular ⟨.polynomial 21,[65, 5, 17],⟨areaIndex (2,4,5),true,(10311/31250)⟩⟩, .regular ⟨.polynomial 22,[18, 54, 53],⟨areaIndex (4,5,7),true,(303631/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[73, 68, 72, 1, 23],⟨areaIndex (2,5,7),true,(68231/500000)⟩⟩, .regular ⟨.polynomial 23,[91, 63, 86, 3, 27],⟨areaIndex (0,3,4),true,(102869/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[90, 64, 84, 75, 26],⟨areaIndex (0,3,5),true,(2557/25000)⟩⟩, .regular ⟨.polynomial 8,[2, 86, 57, 93, 68, 0, 18],⟨areaIndex (2,5,8),true,(26847/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(26847/200000)⟩, ⟨areaIndex (0,3,5),true,(2557/25000)⟩, ⟨areaIndex (0,3,4),true,(102869/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(68231/500000)⟩, ⟨areaIndex (4,5,7),true,(303631/1000000)⟩, ⟨areaIndex (2,4,5),true,(10311/31250)⟩,
   ⟨areaIndex (2,3,4),true,(77313/250000)⟩, ⟨areaIndex (0,3,9),true,(301629/1000000)⟩, ⟨areaIndex (0,2,4),true,(185497/500000)⟩,
   ⟨areaIndex (3,4,8),false,(393837/1000000)⟩, ⟨areaIndex (0,4,8),false,(98923/200000)⟩, ⟨areaIndex (2,5,8),true,(119321/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 25,[87, 10, 9],⟨areaIndex (0,3,4),false,(198863/250000)⟩⟩, .regular ⟨.polynomial 14,[72, 1, 24],⟨areaIndex (2,4,5),true,(172433/500000)⟩⟩,
   .regular ⟨.polynomial 17,[8],⟨areaIndex (2,4,5),false,(172687/250000)⟩⟩, .regular ⟨.polynomial 17,[1],⟨areaIndex (2,3,4),false,(327567/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[60, 79, 91, 16, 58, 52],⟨areaIndex (2,8,9),false,(581161/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[61, 80, 92, 17, 6, 82],⟨areaIndex (3,5,8),true,(20699/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[25, 69, 88, 93, 92, 72, 10],⟨areaIndex (4,5,8),true,(7707/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[25, 66, 89, 91, 14, 71, 69],⟨areaIndex (3,8,9),true,(59269/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[4, 21, 80, 84, 102, 16],⟨areaIndex (0,2,7),true,(151181/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[5, 22, 81, 85, 65, 11],⟨areaIndex (0,3,7),false,(314703/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,4, false⟩,[6, 23, 82, 86, 65, 9],⟨areaIndex (0,4,7),false,(744207/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[7, 24, 83, 87, 7],⟨areaIndex (3,4,7),false,(234567/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(234567/500000)⟩, ⟨areaIndex (0,4,7),false,(744207/1000000)⟩, ⟨areaIndex (0,3,7),false,(314703/500000)⟩,
   ⟨areaIndex (0,2,7),true,(151181/1000000)⟩, ⟨areaIndex (3,8,9),true,(59269/500000)⟩, ⟨areaIndex (4,5,8),true,(7707/62500)⟩,
   ⟨areaIndex (3,5,8),true,(20699/200000)⟩, ⟨areaIndex (2,8,9),false,(581161/1000000)⟩, ⟨areaIndex (2,3,4),false,(327567/500000)⟩,
   ⟨areaIndex (2,4,5),false,(172687/250000)⟩, ⟨areaIndex (2,4,5),true,(172433/500000)⟩, ⟨areaIndex (0,3,4),false,(198863/250000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 25, 84, 88, 42, 78],⟨areaIndex (3,5,7),false,(636291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[9, 26, 85, 89, 10, 42],⟨areaIndex (4,5,7),false,(134519/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[9, 71, 82, 83, 20, 79, 78],⟨areaIndex (3,4,7),true,(25521/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 73, 78, 9, 109, 107, 6],⟨areaIndex (0,2,8),true,(38061/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,4, false⟩,[2, 74, 75, 9, 102, 5],⟨areaIndex (0,4,8),false,(470879/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[3, 75, 76, 10, 46, 5],⟨areaIndex (3,4,8),false,(71971/200000)⟩⟩,
   .regular ⟨.polynomial 18,[2, 102, 89],⟨areaIndex (0,2,4),true,(75261/200000)⟩⟩, .regular ⟨.polynomial 19,[106, 100, 11],⟨areaIndex (0,3,9),true,(152269/500000)⟩⟩,
   .regular ⟨.polynomial 20,[96, 92, 5],⟨areaIndex (2,3,4),true,(62721/200000)⟩⟩, .regular ⟨.polynomial 21,[92, 21, 14],⟨areaIndex (2,4,5),true,(350547/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[16, 85, 80],⟨areaIndex (3,5,7),true,(57899/200000)⟩⟩, .regular ⟨.polynomial 22,[16, 82, 81],⟨areaIndex (4,5,7),true,(4833/15625)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(4833/15625)⟩, ⟨areaIndex (3,5,7),true,(57899/200000)⟩, ⟨areaIndex (2,4,5),true,(350547/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(62721/200000)⟩, ⟨areaIndex (0,3,9),true,(152269/500000)⟩, ⟨areaIndex (0,2,4),true,(75261/200000)⟩,
   ⟨areaIndex (3,4,8),false,(71971/200000)⟩, ⟨areaIndex (0,4,8),false,(470879/1000000)⟩, ⟨areaIndex (0,2,8),true,(38061/200000)⟩,
   ⟨areaIndex (3,4,7),true,(25521/200000)⟩, ⟨areaIndex (4,5,7),false,(134519/250000)⟩, ⟨areaIndex (3,5,7),false,(636291/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 4,[101, 96, 100, 2, 20],⟨areaIndex (2,5,7),true,(148279/1000000)⟩⟩, .regular ⟨.polynomial 23,[119, 91, 26, 4, 55],⟨areaIndex (0,3,4),true,(26631/250000)⟩⟩,
   .regular ⟨.polynomial 27,[121, 103, 27, 57, 77],⟨areaIndex (0,2,5),true,(47001/500000)⟩⟩, .regular ⟨.polynomial 24,[0, 93, 113, 104, 24],⟨areaIndex (0,3,5),true,(106093/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[3, 115, 86, 122, 97, 0, 18],⟨areaIndex (2,5,8),true,(140129/1000000)⟩⟩, .regular ⟨.polynomial 28,[6, 100, 87, 8, 23, 101, 26],⟨areaIndex (3,7,8),true,(95133/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[117, 13, 12],⟨areaIndex (0,3,4),false,(368867/500000)⟩⟩, .regular ⟨.polynomial 29,[107, 100, 1],⟨areaIndex (2,3,8),true,(281133/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[103, 3, 25],⟨areaIndex (2,4,5),true,(356441/1000000)⟩⟩, .regular ⟨.polynomial 17,[12],⟨areaIndex (2,4,5),false,(137279/200000)⟩⟩,
   .regular ⟨.polynomial 17,[1],⟨areaIndex (2,3,4),false,(643559/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[91, 3, 122, 19, 89, 83],⟨areaIndex (2,8,9),false,(289991/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(289991/500000)⟩, ⟨areaIndex (2,3,4),false,(643559/1000000)⟩, ⟨areaIndex (2,4,5),false,(137279/200000)⟩,
   ⟨areaIndex (2,4,5),true,(356441/1000000)⟩, ⟨areaIndex (2,3,8),true,(281133/1000000)⟩, ⟨areaIndex (0,3,4),false,(368867/500000)⟩,
   ⟨areaIndex (3,7,8),true,(95133/1000000)⟩, ⟨areaIndex (2,5,8),true,(140129/1000000)⟩, ⟨areaIndex (0,3,5),true,(106093/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(47001/500000)⟩, ⟨areaIndex (0,3,4),true,(26631/250000)⟩, ⟨areaIndex (2,5,7),true,(148279/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[92, 4, 123, 20, 8, 113],⟨areaIndex (3,5,8),true,(10493/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[27, 7, 119, 124, 123, 103, 13],⟨areaIndex (4,5,8),true,(124961/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[27, 97, 120, 122, 18, 102, 100],⟨areaIndex (3,8,9),true,(59717/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[4, 24, 111, 115, 133, 20],⟨areaIndex (0,2,7),true,(38667/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[5, 25, 112, 116, 96, 14],⟨areaIndex (0,3,7),false,(624023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,4, false⟩,[6, 26, 113, 117, 96, 10],⟨areaIndex (0,4,7),false,(146679/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[7, 27, 114, 118, 7],⟨areaIndex (3,4,7),false,(457559/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 28, 115, 119, 73, 109],⟨areaIndex (3,5,7),false,(315711/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[9, 29, 116, 120, 10, 73],⟨areaIndex (4,5,7),false,(106447/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[9, 102, 113, 114, 24, 110, 109],⟨areaIndex (3,4,7),true,(128373/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 104, 16, 9, 140, 19, 6],⟨areaIndex (0,2,8),true,(38491/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,4, false⟩,[2, 105, 106, 9, 133, 5],⟨areaIndex (0,4,8),false,(230423/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,4,8),false,(230423/500000)⟩, ⟨areaIndex (0,2,8),true,(38491/200000)⟩, ⟨areaIndex (3,4,7),true,(128373/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(106447/200000)⟩, ⟨areaIndex (3,5,7),false,(315711/500000)⟩, ⟨areaIndex (3,4,7),false,(457559/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(146679/200000)⟩, ⟨areaIndex (0,3,7),false,(624023/1000000)⟩, ⟨areaIndex (0,2,7),true,(38667/250000)⟩,
   ⟨areaIndex (3,8,9),true,(59717/500000)⟩, ⟨areaIndex (4,5,8),true,(124961/1000000)⟩, ⟨areaIndex (3,5,8),true,(10493/100000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[3, 106, 107, 10, 77, 5],⟨areaIndex (3,4,8),false,(2809/8000)⟩⟩, .regular ⟨.polynomial 18,[2, 133, 120],⟨areaIndex (0,2,4),true,(75691/200000)⟩⟩,
   .regular ⟨.polynomial 19,[137, 131, 11],⟨areaIndex (0,3,9),true,(152717/500000)⟩⟩, .regular ⟨.polynomial 20,[127, 123, 5],⟨areaIndex (2,3,4),true,(314373/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[123, 23, 14],⟨areaIndex (2,4,5),true,(35809/100000)⟩⟩, .regular ⟨.polynomial 26,[16, 23, 111],⟨areaIndex (3,5,7),true,(293063/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[16, 113, 112],⟨areaIndex (4,5,7),true,(310961/1000000)⟩⟩, .regular ⟨.polynomial 4,[132, 127, 131, 2, 20],⟨areaIndex (2,5,7),true,(38009/250000)⟩⟩,
   .regular ⟨.polynomial 23,[150, 122, 28, 4, 86],⟨areaIndex (0,3,4),true,(26983/250000)⟩⟩, .regular ⟨.polynomial 27,[152, 134, 29, 88, 108],⟨areaIndex (0,2,5),true,(23769/250000)⟩⟩,
   .regular ⟨.polynomial 24,[0, 124, 144, 135, 24],⟨areaIndex (0,3,5),true,(3341/31250)⟩⟩, .regular ⟨.polynomial 8,[3, 146, 117, 153, 128, 0, 18],⟨areaIndex (2,5,8),true,(7101/50000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(7101/50000)⟩, ⟨areaIndex (0,3,5),true,(3341/31250)⟩, ⟨areaIndex (0,2,5),true,(23769/250000)⟩,
   ⟨areaIndex (0,3,4),true,(26983/250000)⟩, ⟨areaIndex (2,5,7),true,(38009/250000)⟩, ⟨areaIndex (4,5,7),true,(310961/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(293063/1000000)⟩, ⟨areaIndex (2,4,5),true,(35809/100000)⟩, ⟨areaIndex (2,3,4),true,(314373/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(152717/500000)⟩, ⟨areaIndex (0,2,4),true,(75691/200000)⟩, ⟨areaIndex (3,4,8),false,(2809/8000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 28,[6, 131, 118, 8, 23, 132, 26],⟨areaIndex (3,7,8),true,(48259/500000)⟩⟩, .regular ⟨.polynomial 25,[148, 13, 12],⟨areaIndex (0,3,4),false,(718971/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[138, 131, 1],⟨areaIndex (2,3,8),true,(141259/500000)⟩⟩, .regular ⟨.polynomial 14,[134, 3, 25],⟨areaIndex (2,4,5),true,(359981/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[12],⟨areaIndex (2,4,5),false,(685627/1000000)⟩⟩, .regular ⟨.polynomial 17,[1],⟨areaIndex (2,3,4),false,(640019/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[122, 3, 153, 19, 120, 114],⟨areaIndex (2,8,9),false,(115901/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[123, 4, 154, 20, 8, 144],⟨areaIndex (3,5,8),true,(2107/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[27, 7, 150, 155, 154, 134, 13],⟨areaIndex (4,5,8),true,(125483/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[27, 128, 151, 153, 18, 133, 131],⟨areaIndex (3,8,9),true,(59969/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[4, 24, 142, 146, 164, 20],⟨areaIndex (0,2,7),true,(38959/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[5, 25, 143, 147, 127, 14],⟨areaIndex (0,3,7),false,(77787/125000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(77787/125000)⟩, ⟨areaIndex (0,2,7),true,(38959/250000)⟩, ⟨areaIndex (3,8,9),true,(59969/500000)⟩,
   ⟨areaIndex (4,5,8),true,(125483/1000000)⟩, ⟨areaIndex (3,5,8),true,(2107/20000)⟩, ⟨areaIndex (2,8,9),false,(115901/200000)⟩,
   ⟨areaIndex (2,3,4),false,(640019/1000000)⟩, ⟨areaIndex (2,4,5),false,(685627/1000000)⟩, ⟨areaIndex (2,4,5),true,(359981/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(141259/500000)⟩, ⟨areaIndex (0,3,4),false,(718971/1000000)⟩, ⟨areaIndex (3,7,8),true,(48259/500000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,4, false⟩,[6, 26, 144, 148, 127, 10],⟨areaIndex (0,4,7),false,(729849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[7, 27, 145, 149, 7],⟨areaIndex (3,4,7),false,(454019/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 28, 146, 150, 104, 140],⟨areaIndex (3,5,7),false,(314949/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[9, 29, 147, 151, 10, 104],⟨areaIndex (4,5,7),false,(530837/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[9, 133, 144, 145, 24, 141, 140],⟨areaIndex (3,4,7),true,(64263/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 135, 16, 9, 171, 19, 6],⟨areaIndex (0,2,8),true,(3026/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,4, false⟩,[2, 136, 137, 9, 164, 5],⟨areaIndex (0,4,8),false,(18313/40000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[3, 137, 138, 10, 108, 5],⟨areaIndex (3,4,8),false,(69709/200000)⟩⟩,
   .regular ⟨.polynomial 18,[2, 164, 151],⟨areaIndex (0,2,4),true,(23729/62500)⟩⟩, .regular ⟨.polynomial 19,[168, 162, 11],⟨areaIndex (0,3,9),true,(152969/500000)⟩⟩,
   .regular ⟨.polynomial 20,[158, 154, 5],⟨areaIndex (2,3,4),true,(157263/500000)⟩⟩, .regular ⟨.polynomial 21,[154, 23, 14],⟨areaIndex (2,4,5),true,(360503/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(360503/1000000)⟩, ⟨areaIndex (2,3,4),true,(157263/500000)⟩, ⟨areaIndex (0,3,9),true,(152969/500000)⟩,
   ⟨areaIndex (0,2,4),true,(23729/62500)⟩, ⟨areaIndex (3,4,8),false,(69709/200000)⟩, ⟨areaIndex (0,4,8),false,(18313/40000)⟩,
   ⟨areaIndex (0,2,8),true,(3026/15625)⟩, ⟨areaIndex (3,4,7),true,(64263/500000)⟩, ⟨areaIndex (4,5,7),false,(530837/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(314949/500000)⟩, ⟨areaIndex (3,4,7),false,(454019/1000000)⟩, ⟨areaIndex (0,4,7),false,(729849/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 26,[16, 23, 142],⟨areaIndex (3,5,7),true,(73717/250000)⟩⟩, .regular ⟨.polynomial 22,[16, 144, 143],⟨areaIndex (4,5,7),true,(311483/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[163, 158, 162, 2, 20],⟨areaIndex (2,5,7),true,(153227/1000000)⟩⟩, .regular ⟨.polynomial 23,[181, 153, 28, 4, 117],⟨areaIndex (0,3,4),true,(54117/500000)⟩⟩,
   .regular ⟨.polynomial 27,[183, 165, 29, 119, 139],⟨areaIndex (0,2,5),true,(95307/1000000)⟩⟩, .regular ⟨.polynomial 24,[0, 155, 175, 166, 24],⟨areaIndex (0,3,5),true,(107063/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[3, 177, 148, 184, 159, 0, 18],⟨areaIndex (2,5,8),true,(28523/200000)⟩⟩, .regular ⟨.polynomial 28,[6, 162, 149, 8, 23, 163, 26],⟨areaIndex (3,7,8),true,(96949/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[179, 13, 12],⟨areaIndex (0,3,4),false,(71337/100000)⟩⟩, .regular ⟨.polynomial 29,[169, 162, 1],⟨areaIndex (2,3,8),true,(282949/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[165, 3, 25],⟨areaIndex (2,4,5),true,(180549/500000)⟩⟩, .regular ⟨.polynomial 17,[12],⟨areaIndex (2,4,5),false,(342737/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(342737/500000)⟩, ⟨areaIndex (2,4,5),true,(180549/500000)⟩, ⟨areaIndex (2,3,8),true,(282949/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(71337/100000)⟩, ⟨areaIndex (3,7,8),true,(96949/1000000)⟩, ⟨areaIndex (2,5,8),true,(28523/200000)⟩,
   ⟨areaIndex (0,3,5),true,(107063/1000000)⟩, ⟨areaIndex (0,2,5),true,(95307/1000000)⟩, ⟨areaIndex (0,3,4),true,(54117/500000)⟩,
   ⟨areaIndex (2,5,7),true,(153227/1000000)⟩, ⟨areaIndex (4,5,7),true,(311483/1000000)⟩, ⟨areaIndex (3,5,7),true,(73717/250000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 17,[1],⟨areaIndex (2,3,4),false,(319451/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[153, 3, 184, 19, 151, 145],⟨areaIndex (2,8,9),false,(144809/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[154, 4, 185, 20, 8, 175],⟨areaIndex (3,5,8),true,(105449/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[27, 7, 181, 186, 185, 165, 13],⟨areaIndex (4,5,8),true,(125651/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[27, 159, 182, 184, 18, 164, 162],⟨areaIndex (3,8,9),true,(120133/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[4, 24, 173, 177, 195, 20],⟨areaIndex (0,2,7),true,(39071/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[5, 25, 174, 178, 158, 14],⟨areaIndex (0,3,7),false,(621767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,4, false⟩,[6, 26, 175, 179, 158, 10],⟨areaIndex (0,4,7),false,(728769/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[7, 27, 176, 180, 7],⟨areaIndex (3,4,7),false,(226451/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 28, 177, 181, 135, 171],⟨areaIndex (3,5,7),false,(629413/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[9, 29, 178, 182, 10, 135],⟨areaIndex (4,5,7),false,(265229/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[9, 164, 175, 176, 24, 172, 171],⟨areaIndex (3,4,7),true,(128567/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(128567/1000000)⟩, ⟨areaIndex (4,5,7),false,(265229/500000)⟩, ⟨areaIndex (3,5,7),false,(629413/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(226451/500000)⟩, ⟨areaIndex (0,4,7),false,(728769/1000000)⟩, ⟨areaIndex (0,3,7),false,(621767/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(39071/250000)⟩, ⟨areaIndex (3,8,9),true,(120133/1000000)⟩, ⟨areaIndex (4,5,8),true,(125651/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(105449/1000000)⟩, ⟨areaIndex (2,8,9),false,(144809/250000)⟩, ⟨areaIndex (2,3,4),false,(319451/500000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 166, 16, 9, 202, 19, 6],⟨areaIndex (0,2,8),true,(193983/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,4, false⟩,[2, 167, 168, 9, 195, 5],⟨areaIndex (0,4,8),false,(456929/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[3, 168, 169, 10, 139, 5],⟨areaIndex (3,4,8),false,(69549/200000)⟩⟩, .regular ⟨.polynomial 18,[2, 195, 182],⟨areaIndex (0,2,4),true,(379983/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[199, 193, 11],⟨areaIndex (0,3,9),true,(306133/1000000)⟩⟩, .regular ⟨.polynomial 20,[189, 185, 5],⟨areaIndex (2,3,4),true,(314567/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[185, 23, 14],⟨areaIndex (2,4,5),true,(180633/500000)⟩⟩, .regular ⟨.polynomial 26,[16, 23, 173],⟨areaIndex (3,5,7),true,(147699/500000)⟩⟩,
   .regular ⟨.polynomial 22,[16, 175, 174],⟨areaIndex (4,5,7),true,(311651/1000000)⟩⟩, .regular ⟨.polynomial 4,[194, 189, 193, 2, 20],⟨areaIndex (2,5,7),true,(76803/500000)⟩⟩,
   .regular ⟨.polynomial 23,[212, 184, 28, 4, 148],⟨areaIndex (0,3,4),true,(108291/1000000)⟩⟩, .regular ⟨.polynomial 27,[214, 196, 29, 150, 170],⟨areaIndex (0,2,5),true,(95349/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(95349/1000000)⟩, ⟨areaIndex (0,3,4),true,(108291/1000000)⟩, ⟨areaIndex (2,5,7),true,(76803/500000)⟩,
   ⟨areaIndex (4,5,7),true,(311651/1000000)⟩, ⟨areaIndex (3,5,7),true,(147699/500000)⟩, ⟨areaIndex (2,4,5),true,(180633/500000)⟩,
   ⟨areaIndex (2,3,4),true,(314567/1000000)⟩, ⟨areaIndex (0,3,9),true,(306133/1000000)⟩, ⟨areaIndex (0,2,4),true,(379983/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(69549/200000)⟩, ⟨areaIndex (0,4,8),false,(456929/1000000)⟩, ⟨areaIndex (0,2,8),true,(193983/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 24,[0, 186, 206, 197, 24],⟨areaIndex (0,3,5),true,(26773/250000)⟩⟩, .regular ⟨.polynomial 8,[3, 208, 179, 215, 190, 0, 18],⟨areaIndex (2,5,8),true,(142797/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[6, 193, 180, 8, 23, 194, 26],⟨areaIndex (3,7,8),true,(48531/500000)⟩⟩, .regular ⟨.polynomial 25,[210, 13, 12],⟨areaIndex (0,3,4),false,(355837/500000)⟩⟩,
   .regular ⟨.polynomial 29,[200, 193, 1],⟨areaIndex (2,3,8),true,(141531/500000)⟩⟩, .regular ⟨.polynomial 14,[196, 3, 25],⟨areaIndex (2,4,5),true,(45181/125000)⟩⟩,
   .regular ⟨.polynomial 17,[12],⟨areaIndex (2,4,5),false,(685433/1000000)⟩⟩, .regular ⟨.polynomial 17,[1],⟨areaIndex (2,3,4),false,(79819/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[184, 3, 215, 19, 182, 176],⟨areaIndex (2,8,9),false,(115833/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[185, 4, 216, 20, 8, 206],⟨areaIndex (3,5,8),true,(1648/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[27, 7, 212, 217, 216, 196, 13],⟨areaIndex (4,5,8),true,(15713/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[27, 190, 213, 215, 18, 195, 193],⟨areaIndex (3,8,9),true,(60099/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(60099/500000)⟩, ⟨areaIndex (4,5,8),true,(15713/125000)⟩, ⟨areaIndex (3,5,8),true,(1648/15625)⟩,
   ⟨areaIndex (2,8,9),false,(115833/200000)⟩, ⟨areaIndex (2,3,4),false,(79819/125000)⟩, ⟨areaIndex (2,4,5),false,(685433/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(45181/125000)⟩, ⟨areaIndex (2,3,8),true,(141531/500000)⟩, ⟨areaIndex (0,3,4),false,(355837/500000)⟩,
   ⟨areaIndex (3,7,8),true,(48531/500000)⟩, ⟨areaIndex (2,5,8),true,(142797/1000000)⟩, ⟨areaIndex (0,3,5),true,(26773/250000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[4, 24, 204, 208, 226, 20],⟨areaIndex (0,2,7),true,(156417/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[5, 25, 205, 209, 189, 14],⟨areaIndex (0,3,7),false,(621607/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,4, false⟩,[6, 26, 206, 210, 189, 10],⟨areaIndex (0,4,7),false,(364219/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[7, 27, 207, 211, 7],⟨areaIndex (3,4,7),false,(56569/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 28, 208, 212, 166, 202],⟨areaIndex (3,5,7),false,(629261/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[9, 29, 209, 213, 10, 166],⟨areaIndex (4,5,7),false,(66293/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[9, 195, 206, 207, 24, 203, 202],⟨areaIndex (3,4,7),true,(64289/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 197, 16, 9, 233, 19, 6],⟨areaIndex (0,2,8),true,(9703/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,4, false⟩,[2, 198, 199, 9, 226, 5],⟨areaIndex (0,4,8),false,(28541/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[3, 199, 200, 10, 170, 5],⟨areaIndex (3,4,8),false,(69499/200000)⟩⟩,
   .regular ⟨.polynomial 18,[2, 226, 213],⟨areaIndex (0,2,4),true,(19003/50000)⟩⟩, .regular ⟨.polynomial 19,[230, 224, 11],⟨areaIndex (0,3,9),true,(153099/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(153099/500000)⟩, ⟨areaIndex (0,2,4),true,(19003/50000)⟩, ⟨areaIndex (3,4,8),false,(69499/200000)⟩,
   ⟨areaIndex (0,4,8),false,(28541/62500)⟩, ⟨areaIndex (0,2,8),true,(9703/50000)⟩, ⟨areaIndex (3,4,7),true,(64289/500000)⟩,
   ⟨areaIndex (4,5,7),false,(66293/125000)⟩, ⟨areaIndex (3,5,7),false,(629261/1000000)⟩, ⟨areaIndex (3,4,7),false,(56569/125000)⟩,
   ⟨areaIndex (0,4,7),false,(364219/500000)⟩, ⟨areaIndex (0,3,7),false,(621607/1000000)⟩, ⟨areaIndex (0,2,7),true,(156417/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 20,[220, 216, 5],⟨areaIndex (2,3,4),true,(157289/500000)⟩⟩, .regular ⟨.polynomial 21,[216, 23, 14],⟨areaIndex (2,4,5),true,(361501/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[16, 23, 204],⟨areaIndex (3,5,7),true,(147767/500000)⟩⟩, .regular ⟨.polynomial 22,[16, 206, 205],⟨areaIndex (4,5,7),true,(38963/125000)⟩⟩,
   .regular ⟨.polynomial 4,[225, 220, 224, 2, 20],⟨areaIndex (2,5,7),true,(6149/40000)⟩⟩, .regular ⟨.polynomial 23,[243, 215, 28, 4, 179],⟨areaIndex (0,3,4),true,(54151/500000)⟩⟩,
   .regular ⟨.polynomial 27,[245, 227, 29, 181, 201],⟨areaIndex (0,2,5),true,(47679/500000)⟩⟩, .regular ⟨.polynomial 24,[0, 217, 237, 228, 24],⟨areaIndex (0,3,5),true,(1071/10000)⟩⟩,
   .regular ⟨.polynomial 8,[3, 239, 210, 246, 221, 0, 18],⟨areaIndex (2,5,8),true,(142853/1000000)⟩⟩, .regular ⟨.polynomial 28,[6, 224, 211, 8, 23, 225, 26],⟨areaIndex (3,7,8),true,(9709/100000)⟩⟩,
   .regular ⟨.polynomial 25,[241, 13, 12],⟨areaIndex (0,3,4),false,(711151/1000000)⟩⟩, .regular ⟨.polynomial 29,[231, 224, 1],⟨areaIndex (2,3,8),true,(28309/100000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(28309/100000)⟩, ⟨areaIndex (0,3,4),false,(711151/1000000)⟩, ⟨areaIndex (3,7,8),true,(9709/100000)⟩,
   ⟨areaIndex (2,5,8),true,(142853/1000000)⟩, ⟨areaIndex (0,3,5),true,(1071/10000)⟩, ⟨areaIndex (0,2,5),true,(47679/500000)⟩,
   ⟨areaIndex (0,3,4),true,(54151/500000)⟩, ⟨areaIndex (2,5,7),true,(6149/40000)⟩, ⟨areaIndex (4,5,7),true,(38963/125000)⟩,
   ⟨areaIndex (3,5,7),true,(147767/500000)⟩, ⟨areaIndex (2,4,5),true,(361501/1000000)⟩, ⟨areaIndex (2,3,4),true,(157289/500000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 14,[227, 3, 25],⟨areaIndex (2,4,5),true,(361557/1000000)⟩⟩, .regular ⟨.polynomial 17,[12],⟨areaIndex (2,4,5),false,(342711/500000)⟩⟩,
   .regular ⟨.polynomial 17,[1],⟨areaIndex (2,3,4),false,(638443/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[215, 3, 246, 19, 213, 207],⟨areaIndex (2,8,9),false,(144787/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[216, 4, 247, 20, 8, 237],⟨areaIndex (3,5,8),true,(52739/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[27, 7, 243, 248, 247, 227, 13],⟨areaIndex (4,5,8),true,(3143/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[27, 221, 244, 246, 18, 226, 224],⟨areaIndex (3,8,9),true,(120219/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[4, 24, 235, 239, 257, 20],⟨areaIndex (0,2,7),true,(78227/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[5, 25, 236, 240, 220, 14],⟨areaIndex (0,3,7),false,(310779/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,4, false⟩,[6, 26, 237, 241, 220, 10],⟨areaIndex (0,4,7),false,(45521/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[7, 27, 238, 242, 7],⟨areaIndex (3,4,7),false,(452443/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 28, 239, 243, 197, 233],⟨areaIndex (3,5,7),false,(314607/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(314607/500000)⟩, ⟨areaIndex (3,4,7),false,(452443/1000000)⟩, ⟨areaIndex (0,4,7),false,(45521/62500)⟩,
   ⟨areaIndex (0,3,7),false,(310779/500000)⟩, ⟨areaIndex (0,2,7),true,(78227/500000)⟩, ⟨areaIndex (3,8,9),true,(120219/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(3143/25000)⟩, ⟨areaIndex (3,5,8),true,(52739/500000)⟩, ⟨areaIndex (2,8,9),false,(144787/250000)⟩,
   ⟨areaIndex (2,3,4),false,(638443/1000000)⟩, ⟨areaIndex (2,4,5),false,(342711/500000)⟩, ⟨areaIndex (2,4,5),true,(361557/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[9, 29, 240, 244, 10, 197],⟨areaIndex (4,5,7),false,(53031/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[9, 226, 237, 238, 24, 234, 233],⟨areaIndex (3,4,7),true,(128581/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 228, 16, 9, 264, 19, 6],⟨areaIndex (0,2,8),true,(194081/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,4, false⟩,[2, 229, 230, 9, 257, 5],⟨areaIndex (0,4,8),false,(114143/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[3, 230, 231, 10, 201, 5],⟨areaIndex (3,4,8),false,(347417/1000000)⟩⟩, .regular ⟨.polynomial 18,[2, 257, 244],⟨areaIndex (0,2,4),true,(380081/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[261, 255, 11],⟨areaIndex (0,3,9),true,(306219/1000000)⟩⟩, .regular ⟨.polynomial 20,[251, 247, 5],⟨areaIndex (2,3,4),true,(314581/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[247, 23, 14],⟨areaIndex (2,4,5),true,(361573/1000000)⟩⟩, .regular ⟨.polynomial 26,[16, 23, 235],⟨areaIndex (3,5,7),true,(18473/62500)⟩⟩,
   .regular ⟨.polynomial 22,[16, 237, 236],⟨areaIndex (4,5,7),true,(7793/25000)⟩⟩, .regular ⟨.polynomial 4,[256, 251, 255, 2, 20],⟨areaIndex (2,5,7),true,(76881/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(76881/500000)⟩, ⟨areaIndex (4,5,7),true,(7793/25000)⟩, ⟨areaIndex (3,5,7),true,(18473/62500)⟩,
   ⟨areaIndex (2,4,5),true,(361573/1000000)⟩, ⟨areaIndex (2,3,4),true,(314581/1000000)⟩, ⟨areaIndex (0,3,9),true,(306219/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(380081/1000000)⟩, ⟨areaIndex (3,4,8),false,(347417/1000000)⟩, ⟨areaIndex (0,4,8),false,(114143/250000)⟩,
   ⟨areaIndex (0,2,8),true,(194081/1000000)⟩, ⟨areaIndex (3,4,7),true,(128581/1000000)⟩, ⟨areaIndex (4,5,7),false,(53031/100000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 23,[274, 246, 28, 4, 210],⟨areaIndex (0,3,4),true,(54153/500000)⟩⟩, .regular ⟨.polynomial 27,[276, 258, 29, 212, 232],⟨areaIndex (0,2,5),true,(298/3125)⟩⟩,
   .regular ⟨.polynomial 24,[0, 248, 268, 259, 24],⟨areaIndex (0,3,5),true,(53551/500000)⟩⟩, .regular ⟨.polynomial 8,[3, 270, 241, 277, 252, 0, 18],⟨areaIndex (2,5,8),true,(14287/100000)⟩⟩,
   .regular ⟨.polynomial 28,[6, 255, 242, 8, 23, 256, 26],⟨areaIndex (3,7,8),true,(48549/500000)⟩⟩, .regular ⟨.polynomial 25,[272, 13, 12],⟨areaIndex (0,3,4),false,(710989/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[262, 255, 1],⟨areaIndex (2,3,8),true,(141549/500000)⟩⟩, .regular ⟨.polynomial 14,[258, 3, 25],⟨areaIndex (2,4,5),true,(36159/100000)⟩⟩,
   .regular ⟨.polynomial 17,[12],⟨areaIndex (2,4,5),false,(685419/1000000)⟩⟩, .regular ⟨.polynomial 17,[1],⟨areaIndex (2,3,4),false,(63841/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[246, 3, 277, 19, 7, 267],⟨areaIndex (3,5,8),true,(105479/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[26, 6, 273, 278, 277, 257, 12],⟨areaIndex (4,5,8),true,(5029/40000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(5029/40000)⟩, ⟨areaIndex (3,5,8),true,(105479/1000000)⟩, ⟨areaIndex (2,3,4),false,(63841/100000)⟩,
   ⟨areaIndex (2,4,5),false,(685419/1000000)⟩, ⟨areaIndex (2,4,5),true,(36159/100000)⟩, ⟨areaIndex (2,3,8),true,(141549/500000)⟩,
   ⟨areaIndex (0,3,4),false,(710989/1000000)⟩, ⟨areaIndex (3,7,8),true,(48549/500000)⟩, ⟨areaIndex (2,5,8),true,(14287/100000)⟩,
   ⟨areaIndex (0,3,5),true,(53551/500000)⟩, ⟨areaIndex (0,2,5),true,(298/3125)⟩, ⟨areaIndex (0,3,4),true,(54153/500000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[26, 251, 274, 276, 17, 256, 254],⟨areaIndex (3,8,9),true,(4809/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[3, 23, 265, 269, 287, 19],⟨areaIndex (0,2,7),true,(78233/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[4, 24, 266, 270, 250, 13],⟨areaIndex (0,3,7),false,(621543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,4, false⟩,[5, 25, 267, 271, 250, 9],⟨areaIndex (0,4,7),false,(45519/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[6, 26, 268, 272, 226, 262],⟨areaIndex (3,5,7),false,(629199/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[0, 255, 12, 6, 291, 15, 3],⟨areaIndex (0,2,8),true,(97043/500000)⟩⟩,
   .regular ⟨.polynomial 19,[285, 279, 5],⟨areaIndex (0,3,9),true,(12249/40000)⟩⟩, .regular ⟨.polynomial 21,[270, 15, 7],⟨areaIndex (2,4,5),true,(72319/200000)⟩⟩,
   .regular ⟨.polynomial 26,[9, 15, 258],⟨areaIndex (3,5,7),true,(295577/1000000)⟩⟩, .regular ⟨.polynomial 22,[9, 260, 259],⟨areaIndex (4,5,7),true,(12469/40000)⟩⟩,
   .regular ⟨.polynomial 4,[279, 274, 278, 2, 12],⟨areaIndex (2,5,7),true,(153773/1000000)⟩⟩, .regular ⟨.polynomial 24,[21, 269, 289, 280, 14],⟨areaIndex (0,3,5),true,(107103/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(107103/1000000)⟩, ⟨areaIndex (2,5,7),true,(153773/1000000)⟩, ⟨areaIndex (4,5,7),true,(12469/40000)⟩,
   ⟨areaIndex (3,5,7),true,(295577/1000000)⟩, ⟨areaIndex (2,4,5),true,(72319/200000)⟩, ⟨areaIndex (0,3,9),true,(12249/40000)⟩,
   ⟨areaIndex (0,2,8),true,(97043/500000)⟩, ⟨areaIndex (3,5,7),false,(629199/1000000)⟩, ⟨areaIndex (0,4,7),false,(45519/62500)⟩,
   ⟨areaIndex (0,3,7),false,(621543/1000000)⟩, ⟨areaIndex (0,2,7),true,(78233/500000)⟩, ⟨areaIndex (3,8,9),true,(4809/40000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 8,[1, 291, 262, 298, 273, 0, 9],⟨areaIndex (2,5,8),true,(1143/8000)⟩⟩, .regular ⟨.polynomial 28,[4, 276, 263, 29, 14, 277, 16],⟨areaIndex (3,7,8),true,(971/10000)⟩⟩,
   .regular ⟨.polynomial 30,[293, 288, 0],⟨areaIndex (0,3,7),true,(2831/10000)⟩⟩, .regular ⟨.polynomial 29,[283, 276, 1],⟨areaIndex (2,3,8),true,(2831/10000)⟩⟩,
   .regular ⟨.polynomial 14,[279, 3, 16],⟨areaIndex (2,4,5),true,(226/625)⟩⟩, .regular ⟨.polynomial 17,[0],⟨areaIndex (2,3,4),false,(399/625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[266, 2, 297, 12, 264, 258],⟨areaIndex (2,8,9),false,(289571/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[267, 3, 298, 13, 7, 288],⟨areaIndex (3,5,8),true,(2637/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[17, 6, 294, 299, 298, 278, 10],⟨areaIndex (4,5,8),true,(125727/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[17, 272, 295, 297, 14, 277, 275],⟨areaIndex (3,8,9),true,(120227/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[4, 44, 286, 290, 270, 33],⟨areaIndex (0,3,7),false,(621539/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[5, 45, 287, 291, 292, 6],⟨areaIndex (2,5,7),true,(9611/62500)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(9611/62500)⟩, ⟨areaIndex (0,3,7),false,(621539/1000000)⟩, ⟨areaIndex (3,8,9),true,(120227/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(125727/1000000)⟩, ⟨areaIndex (3,5,8),true,(2637/25000)⟩, ⟨areaIndex (2,8,9),false,(289571/500000)⟩,
   ⟨areaIndex (2,3,4),false,(399/625)⟩, ⟨areaIndex (2,4,5),true,(226/625)⟩, ⟨areaIndex (2,3,8),true,(2831/10000)⟩,
   ⟨areaIndex (0,3,7),true,(2831/10000)⟩, ⟨areaIndex (3,7,8),true,(971/10000)⟩, ⟨areaIndex (2,5,8),true,(1143/8000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[6, 46, 288, 292, 246, 282],⟨areaIndex (3,5,7),false,(125839/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[6, 274, 285, 286, 41, 282, 281],⟨areaIndex (3,4,7),true,(64291/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[1, 276, 12, 6, 298, 249, 297],⟨areaIndex (1,2,8),true,(37299/250000)⟩⟩, .regular ⟨.polynomial 19,[306, 300, 5],⟨areaIndex (0,3,9),true,(306227/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[296, 292, 2],⟨areaIndex (2,3,4),true,(157291/500000)⟩⟩, .regular ⟨.polynomial 27,[316, 298, 17, 252, 272],⟨areaIndex (0,2,5),true,(95361/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[6, 309, 280, 316, 291, 18, 7],⟨areaIndex (2,5,8),true,(142877/1000000)⟩⟩, .regular ⟨.polynomial 14,[294, 0, 10],⟨areaIndex (2,4,5),true,(90401/250000)⟩⟩,
   .regular ⟨.polynomial 17,[3],⟨areaIndex (2,4,5),false,(342709/500000)⟩⟩, .regular ⟨.polynomial 17,[1],⟨areaIndex (2,3,4),false,(159599/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[0, 8, 298, 302, 4, 22, 312],⟨areaIndex (0,5,7),true,(9553/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[1, 9, 299, 303, 257, 293],⟨areaIndex (3,5,7),false,(629193/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(629193/1000000)⟩, ⟨areaIndex (0,5,7),true,(9553/100000)⟩, ⟨areaIndex (2,3,4),false,(159599/250000)⟩,
   ⟨areaIndex (2,4,5),false,(342709/500000)⟩, ⟨areaIndex (2,4,5),true,(90401/250000)⟩, ⟨areaIndex (2,5,8),true,(142877/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(95361/1000000)⟩, ⟨areaIndex (2,3,4),true,(157291/500000)⟩, ⟨areaIndex (0,3,9),true,(306227/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(37299/250000)⟩, ⟨areaIndex (3,4,7),true,(64291/500000)⟩, ⟨areaIndex (3,5,7),false,(125839/200000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[2, 10, 300, 304, 3, 257],⟨areaIndex (4,5,7),false,(66287/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,5, true⟩,[0, 287, 288, 16, 295, 1],⟨areaIndex (3,5,8),false,(98049/250000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,5,8),false,(98049/250000)⟩, ⟨areaIndex (4,5,7),false,(66287/125000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,3,7),true,(2831/10000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(306227/1000000)⟩, ⟨areaIndex (0,5,7),true,(9553/100000)⟩,
   ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (1,2,8),true,(37299/250000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(157291/500000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(2831/10000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),false,(98049/250000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state23.contains) = true := by decide +kernel
  intro e he
  exact hb24 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmmmmpStage0
