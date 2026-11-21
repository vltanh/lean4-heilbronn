module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmpppm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmpppmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119901/1000000),(41667/50000)), ((105669/1000000),(146931/250000)), ((125711/250000),(881163/1000000)), ((415953/1000000),(902307/1000000)), ((125711/250000),(881163/1000000)), ((415943/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((105669/1000000),(557571/1000000)), ((128011/1000000),(724353/1000000)), ((53949/200000),(788283/1000000)), ((508943/1000000),(907/1000)), ((335891/500000),(1)), ((119903/1000000),(657917/1000000))]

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
   Bracket.fact (2,4,8) true, Bracket.fact (3,5,8) false, Bracket.fact (0,2,8) true,
   Bracket.fact (1,5,8) false, Bracket.fact (4,7,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (3,5,7) true, Bracket.fact (1,5,7) false, Bracket.fact (4,8,9) true,
   Bracket.fact (0,8,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(21122912363/25000000000)⟩, ⟨areaIndex (3,4,5),false,(14601299289/25000000000)⟩, ⟨areaIndex (2,4,5),false,(881163/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(237718915277/250000000000)⟩, ⟨areaIndex (1,2,4),false,(387747/500000)⟩, ⟨areaIndex (0,2,4),false,(881163/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(894111168621/1000000000000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(279/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(10398700711/25000000000)⟩, ⟨areaIndex (2,3,4),true,(118837/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (21122912363/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (14601299289/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (881163/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (237718915277/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (387747/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881163/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (894111168621/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (10398700711/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118837/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,2,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (3,4,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,2,4,7,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨4,0,2,5,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨4,2,5,7,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 2 4 0 3 5 7

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 2 4 0 3 5 8

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 2 5 0 3 4 7

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 3 5 2 4 7 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 3 7 0 2 4 5

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 4 8 2 3 5 7

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 7 8 0 2 4 5

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (2,4,7,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (2,5,7,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (3,4,5,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def terms18 : SignedPoly := [((1),[(3,4,7),(3,4,5)]), ((-1023/1000),[(3,4,7)]), ((1023/1000),[(3,5,7)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 7) (c := 0) (d := 5) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms19 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((-1),[(4,7,8)]), ((-1),[(5,7,8)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 5 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation23 : Relation := .fan (0,3,4) 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .plucker ⟨2,0,3,4,5⟩

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .plucker ⟨2,1,4,5,9⟩

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨4,0,2,7,8⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (0,2,4,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def terms30 : SignedPoly := [((1),[(2,4,7),(3,4,7)]), ((-1023/1000),[(2,4,7)]), ((1023/1000),[(2,3,7)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 7) (b := 2) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation31 : Relation := .plucker ⟨5,0,3,4,7⟩

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .fan (0,2,3) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause33 : Clause := [(relation33.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   clause18_holds S hs,
   clause19_holds S hs,
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   clause30_holds S hs,
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[5, 32, 27],⟨areaIndex (2,4,7),false,(695163/1000000)⟩⟩, .regular ⟨.polynomial 1,[6, 27, 16],⟨areaIndex (0,2,8),false,(695163/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 13, 11],⟨areaIndex (4,5,8),false,(99513/250000)⟩⟩, .regular ⟨.polynomial 3,[37, 26, 35, 29, 1],⟨areaIndex (0,4,7),true,(52643/500000)⟩⟩,
   .regular ⟨.polynomial 4,[38, 17, 37, 20, 6],⟨areaIndex (0,2,7),true,(25673/250000)⟩⟩, .regular ⟨.polynomial 5,[25, 18, 24, 21, 7],⟨areaIndex (2,3,7),true,(72121/500000)⟩⟩,
   .regular ⟨.polynomial 6,[34, 22, 2, 23, 11],⟨areaIndex (4,5,7),true,(112369/1000000)⟩⟩, .regular ⟨.polynomial 7,[24, 14, 22, 0, 6],⟨areaIndex (4,5,8),true,(107877/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[38, 24, 33, 28, 37, 25, 13],⟨areaIndex (3,5,7),true,(23047/200000)⟩⟩, .regular ⟨.polynomial 9,[39, 24, 18, 43, 33, 29, 11],⟨areaIndex (0,3,8),true,(23901/250000)⟩⟩,
   .regular ⟨.polynomial 10,[41, 23, 22, 43, 39, 27, 13],⟨areaIndex (0,4,7),true,(122451/1000000)⟩⟩, .regular ⟨.polynomial 11,[27, 20, 18, 30, 26, 2, 12],⟨areaIndex (2,7,8),true,(129007/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(129007/1000000)⟩, ⟨areaIndex (0,4,7),true,(122451/1000000)⟩, ⟨areaIndex (0,3,8),true,(23901/250000)⟩,
   ⟨areaIndex (3,5,7),true,(23047/200000)⟩, ⟨areaIndex (4,5,8),true,(107877/1000000)⟩, ⟨areaIndex (4,5,7),true,(112369/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(72121/500000)⟩, ⟨areaIndex (0,2,7),true,(25673/250000)⟩, ⟨areaIndex (0,4,7),true,(52643/500000)⟩,
   ⟨areaIndex (4,5,8),false,(99513/250000)⟩, ⟨areaIndex (0,2,8),false,(695163/1000000)⟩, ⟨areaIndex (2,4,7),false,(695163/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[29, 41, 40, 6, 45, 24, 17],⟨areaIndex (3,5,7),true,(29479/250000)⟩⟩, .regular ⟨.polynomial 13,[32, 20, 0, 28, 26, 24, 10],⟨areaIndex (2,3,7),true,(146459/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[31, 37, 42, 2, 47, 21, 19],⟨areaIndex (5,7,8),true,(96677/1000000)⟩⟩, .regular ⟨.polynomial 15,[30, 3, 22],⟨areaIndex (2,4,7),true,(315007/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[29, 4, 1],⟨areaIndex (2,5,8),true,(79671/250000)⟩⟩, .regular ⟨.polynomial 17,[28, 26, 9],⟨areaIndex (3,4,5),true,(293877/1000000)⟩⟩,
   .support 18 ⟨areaIndex (3,4,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [30, 19] ⟨areaIndex (3,5,7),true,(119713/1000000)⟩, .regular ⟨.polynomial 19,[1],⟨areaIndex (2,3,5),false,(706123/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[37],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[27, 7, 50, 16, 49, 38, 3],⟨areaIndex (4,5,7),true,(178583/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[28, 8, 51, 17, 46, 5, 31],⟨areaIndex (5,7,8),true,(58237/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[3, 4, 36, 9, 43, 25],⟨areaIndex (2,4,7),false,(60007/100000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(60007/100000)⟩, ⟨areaIndex (5,7,8),true,(58237/500000)⟩, ⟨areaIndex (4,5,7),true,(178583/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(706123/1000000)⟩, ⟨areaIndex (3,5,7),true,(119713/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(293877/1000000)⟩, ⟨areaIndex (2,5,8),true,(79671/250000)⟩, ⟨areaIndex (2,4,7),true,(315007/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(96677/1000000)⟩, ⟨areaIndex (2,3,7),true,(146459/1000000)⟩, ⟨areaIndex (3,5,7),true,(29479/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[4, 5, 37, 10, 3, 25],⟨areaIndex (3,4,7),false,(45999/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[27, 3, 38, 9, 59, 58],⟨areaIndex (0,2,7),true,(26623/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[28, 4, 39, 10, 46, 45],⟨areaIndex (2,3,7),true,(161239/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,0,4, true⟩,[3, 34, 15, 42, 61, 16],⟨areaIndex (0,4,8),true,(25307/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,7), 8,4,5, false⟩,[4, 35, 16, 43, 45, 6],⟨areaIndex (4,5,8),true,(67617/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[30, 0, 38, 40, 58, 18, 54],⟨areaIndex (0,7,8),true,(97689/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[0, 37],⟨areaIndex (0,2,4),true,(697539/1000000)⟩⟩, .regular ⟨.polynomial 22,[38, 8],⟨areaIndex (2,4,5),true,(179081/250000)⟩⟩,
   .regular ⟨.polynomial 1,[37, 4, 47],⟨areaIndex (0,2,8),false,(165407/250000)⟩⟩, .regular ⟨.polynomial 23,[23, 5, 44],⟨areaIndex (0,3,4),true,(315139/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[45, 43, 5],⟨areaIndex (3,4,5),true,(160617/500000)⟩⟩, .regular ⟨.polynomial 3,[4, 5, 9, 7, 2],⟨areaIndex (0,4,7),true,(123357/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(123357/1000000)⟩, ⟨areaIndex (3,4,5),true,(160617/500000)⟩, ⟨areaIndex (0,3,4),true,(315139/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(165407/250000)⟩, ⟨areaIndex (2,4,5),true,(179081/250000)⟩, ⟨areaIndex (0,2,4),true,(697539/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(97689/1000000)⟩, ⟨areaIndex (4,5,8),true,(67617/500000)⟩, ⟨areaIndex (0,4,8),true,(25307/200000)⟩,
   ⟨areaIndex (2,3,7),true,(161239/1000000)⟩, ⟨areaIndex (0,2,7),true,(26623/250000)⟩, ⟨areaIndex (3,4,7),false,(45999/100000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 24,[41, 16, 69, 56, 4],⟨areaIndex (0,2,3),false,(853187/1000000)⟩⟩, .regular ⟨.polynomial 4,[6, 50, 70, 21, 39],⟨areaIndex (0,2,7),true,(53433/500000)⟩⟩,
   .regular ⟨.polynomial 25,[60, 52, 59, 6, 42],⟨areaIndex (2,5,9),true,(97057/1000000)⟩⟩, .regular ⟨.polynomial 26,[59, 0, 57, 7, 19],⟨areaIndex (2,4,9),true,(110677/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[9, 47, 4, 55, 16],⟨areaIndex (0,4,8),true,(15903/125000)⟩⟩, .regular ⟨.polynomial 28,[9, 51, 1, 6, 41],⟨areaIndex (2,3,4),true,(30231/250000)⟩⟩,
   .regular ⟨.polynomial 7,[10, 49, 57, 20, 18],⟨areaIndex (4,5,8),true,(69347/500000)⟩⟩, .regular ⟨.polynomial 8,[73, 27, 68, 1, 72, 11, 48],⟨areaIndex (3,5,7),true,(121611/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[74, 59, 53, 13, 68, 2, 46],⟨areaIndex (0,3,8),true,(96197/1000000)⟩⟩, .regular ⟨.polynomial 10,[11, 58, 57, 78, 74, 13, 25],⟨areaIndex (0,4,7),true,(86297/500000)⟩⟩,
   .regular ⟨.polynomial 11,[30, 55, 53, 65, 61, 2, 47],⟨areaIndex (2,7,8),true,(33939/250000)⟩⟩, .regular ⟨.polynomial 12,[15, 76, 75, 20, 80, 59, 52],⟨areaIndex (3,5,7),true,(61033/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(61033/500000)⟩, ⟨areaIndex (2,7,8),true,(33939/250000)⟩, ⟨areaIndex (0,4,7),true,(86297/500000)⟩,
   ⟨areaIndex (0,3,8),true,(96197/1000000)⟩, ⟨areaIndex (3,5,7),true,(121611/1000000)⟩, ⟨areaIndex (4,5,8),true,(69347/500000)⟩,
   ⟨areaIndex (2,3,4),true,(30231/250000)⟩, ⟨areaIndex (0,4,8),true,(15903/125000)⟩, ⟨areaIndex (2,4,9),true,(110677/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(97057/1000000)⟩, ⟨areaIndex (0,2,7),true,(53433/500000)⟩, ⟨areaIndex (0,2,3),false,(853187/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 29,[53, 7, 63],⟨areaIndex (0,2,8),false,(660939/1000000)⟩⟩, .regular ⟨.polynomial 15,[64, 2, 56],⟨areaIndex (2,4,7),true,(80439/250000)⟩⟩,
   .regular ⟨.polynomial 16,[63, 3, 27],⟨areaIndex (2,5,8),true,(34523/100000)⟩⟩, .regular ⟨.polynomial 17,[62, 60, 8],⟨areaIndex (3,4,5),true,(162347/500000)⟩⟩,
   .support 30 ⟨areaIndex (2,4,7), areaIndex (3,4,7), areaIndex (2,3,7), (1023/1000)⟩ [2, 27] ⟨areaIndex (2,3,7),true,(177079/1000000)⟩, .regular ⟨.polynomial 19,[1],⟨areaIndex (2,3,5),false,(337653/500000)⟩⟩,
   .regular ⟨.polynomial 20,[12],⟨areaIndex (2,4,5),false,(219769/250000)⟩⟩, .regular ⟨.polynomial 20,[23],⟨areaIndex (2,3,4),false,(70919/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[19, 3, 85, 18, 80, 5, 65],⟨areaIndex (5,7,8),true,(120493/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[8, 10, 27, 19, 85, 25, 14],⟨areaIndex (4,5,7),true,(192517/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[4, 10, 71, 5, 16, 3],⟨areaIndex (2,4,7),false,(291231/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[5, 11, 72, 6, 3, 60],⟨areaIndex (3,4,7),false,(17973/40000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(17973/40000)⟩, ⟨areaIndex (2,4,7),false,(291231/500000)⟩, ⟨areaIndex (4,5,7),true,(192517/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(120493/1000000)⟩, ⟨areaIndex (2,3,4),false,(70919/250000)⟩, ⟨areaIndex (2,4,5),false,(219769/250000)⟩,
   ⟨areaIndex (2,3,5),false,(337653/500000)⟩, ⟨areaIndex (2,3,7),true,(177079/1000000)⟩, ⟨areaIndex (3,4,5),true,(162347/500000)⟩,
   ⟨areaIndex (2,5,8),true,(34523/100000)⟩, ⟨areaIndex (2,4,7),true,(80439/250000)⟩, ⟨areaIndex (0,2,8),false,(660939/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,7), 8,0,4, true⟩,[1, 67, 13, 75, 29, 14],⟨areaIndex (0,4,8),true,(138931/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,4,5, false⟩,[2, 68, 14, 76, 29, 3],⟨areaIndex (4,5,8),true,(145111/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[63, 0, 71, 73, 91, 16, 87],⟨areaIndex (0,7,8),true,(105673/1000000)⟩⟩, .regular ⟨.polynomial 21,[0, 70],⟨areaIndex (0,2,4),true,(705523/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[71, 7],⟨areaIndex (2,4,5),true,(720343/1000000)⟩⟩, .regular ⟨.polynomial 23,[20, 4, 76],⟨areaIndex (0,3,4),true,(5127/15625)⟩⟩,
   .regular ⟨.polynomial 2,[77, 75, 4],⟨areaIndex (3,4,5),true,(331111/1000000)⟩⟩, .regular ⟨.polynomial 24,[72, 13, 100, 25, 2],⟨areaIndex (0,2,3),false,(40523/50000)⟩⟩,
   .regular ⟨.polynomial 4,[4, 81, 101, 18, 13],⟨areaIndex (0,2,7),true,(54339/500000)⟩⟩, .regular ⟨.polynomial 25,[91, 29, 90, 4, 73],⟨areaIndex (2,5,9),true,(49829/500000)⟩⟩,
   .regular ⟨.polynomial 26,[28, 0, 88, 5, 16],⟨areaIndex (2,4,9),true,(117047/1000000)⟩⟩, .regular ⟨.polynomial 27,[7, 78, 25, 86, 12],⟨areaIndex (0,4,8),true,(70103/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(70103/500000)⟩, ⟨areaIndex (2,4,9),true,(117047/1000000)⟩, ⟨areaIndex (2,5,9),true,(49829/500000)⟩,
   ⟨areaIndex (0,2,7),true,(54339/500000)⟩, ⟨areaIndex (0,2,3),false,(40523/50000)⟩, ⟨areaIndex (3,4,5),true,(331111/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(5127/15625)⟩, ⟨areaIndex (2,4,5),true,(720343/1000000)⟩, ⟨areaIndex (0,2,4),true,(705523/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(105673/1000000)⟩, ⟨areaIndex (4,5,8),true,(145111/1000000)⟩, ⟨areaIndex (0,4,8),true,(138931/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 28,[7, 82, 1, 5, 72],⟨areaIndex (2,3,4),true,(125157/1000000)⟩⟩, .regular ⟨.polynomial 7,[8, 80, 88, 15, 14],⟨areaIndex (4,5,8),true,(145753/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[104, 24, 99, 1, 103, 9, 79],⟨areaIndex (3,5,7),true,(61597/500000)⟩⟩, .regular ⟨.polynomial 9,[105, 90, 84, 11, 99, 2, 20],⟨areaIndex (0,3,8),true,(48859/500000)⟩⟩,
   .regular ⟨.polynomial 10,[10, 89, 88, 109, 105, 11, 22],⟨areaIndex (0,4,7),true,(182813/1000000)⟩⟩, .regular ⟨.polynomial 11,[27, 86, 84, 96, 92, 2, 78],⟨areaIndex (2,7,8),true,(68541/500000)⟩⟩,
   .regular ⟨.polynomial 12,[13, 107, 106, 25, 111, 90, 83],⟨areaIndex (3,5,7),true,(62081/500000)⟩⟩, .regular ⟨.polynomial 29,[84, 7, 94],⟨areaIndex (0,2,8),false,(647957/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[95, 2, 87],⟨areaIndex (2,4,7),true,(161541/500000)⟩⟩, .regular ⟨.polynomial 16,[94, 3, 24],⟨areaIndex (2,5,8),true,(14023/40000)⟩⟩,
   .regular ⟨.polynomial 17,[93, 91, 8],⟨areaIndex (3,4,5),true,(331753/1000000)⟩⟩, .support 30 ⟨areaIndex (2,4,7), areaIndex (3,4,7), areaIndex (2,3,7), (1023/1000)⟩ [2, 23] ⟨areaIndex (2,3,7),true,(22647/125000)⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(22647/125000)⟩, ⟨areaIndex (3,4,5),true,(331753/1000000)⟩, ⟨areaIndex (2,5,8),true,(14023/40000)⟩,
   ⟨areaIndex (2,4,7),true,(161541/500000)⟩, ⟨areaIndex (0,2,8),false,(647957/1000000)⟩, ⟨areaIndex (3,5,7),true,(62081/500000)⟩,
   ⟨areaIndex (2,7,8),true,(68541/500000)⟩, ⟨areaIndex (0,4,7),true,(182813/1000000)⟩, ⟨areaIndex (0,3,8),true,(48859/500000)⟩,
   ⟨areaIndex (3,5,7),true,(61597/500000)⟩, ⟨areaIndex (4,5,8),true,(145753/1000000)⟩, ⟨areaIndex (2,3,4),true,(125157/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 19,[1],⟨areaIndex (2,3,5),false,(668247/1000000)⟩⟩, .regular ⟨.polynomial 20,[12],⟨areaIndex (2,4,5),false,(874843/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[21],⟨areaIndex (2,3,4),false,(279657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[19, 3, 116, 18, 111, 5, 96],⟨areaIndex (5,7,8),true,(30639/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[8, 10, 25, 19, 116, 23, 14],⟨areaIndex (4,5,7),true,(204159/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[4, 10, 102, 5, 16, 3],⟨areaIndex (2,4,7),false,(917/1600)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[5, 11, 103, 6, 3, 91],⟨areaIndex (3,4,7),false,(446213/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[5, 2, 104, 10, 5],⟨areaIndex (4,5,7),false,(458761/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,7), 8,0,4, true⟩,[2, 99, 14, 107, 28, 15],⟨areaIndex (0,4,8),true,(36037/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,4,5, false⟩,[3, 100, 15, 108, 28, 4],⟨areaIndex (4,5,8),true,(150017/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[95, 0, 103, 105, 123, 17, 119],⟨areaIndex (0,7,8),true,(107301/1000000)⟩⟩, .regular ⟨.polynomial 21,[0, 102],⟨areaIndex (0,2,4),true,(707151/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(707151/1000000)⟩, ⟨areaIndex (0,7,8),true,(107301/1000000)⟩, ⟨areaIndex (4,5,8),true,(150017/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(36037/250000)⟩, ⟨areaIndex (4,5,7),false,(458761/1000000)⟩, ⟨areaIndex (3,4,7),false,(446213/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(917/1600)⟩, ⟨areaIndex (4,5,7),true,(204159/1000000)⟩, ⟨areaIndex (5,7,8),true,(30639/250000)⟩,
   ⟨areaIndex (2,3,4),false,(279657/1000000)⟩, ⟨areaIndex (2,4,5),false,(874843/1000000)⟩, ⟨areaIndex (2,3,5),false,(668247/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 22,[103, 8],⟨areaIndex (2,4,5),true,(361203/500000)⟩⟩, .regular ⟨.polynomial 23,[21, 4, 108],⟨areaIndex (0,3,4),true,(167433/500000)⟩⟩,
   .regular ⟨.polynomial 2,[109, 107, 4],⟨areaIndex (3,4,5),true,(336017/1000000)⟩⟩, .regular ⟨.polynomial 24,[104, 14, 132, 26, 2],⟨areaIndex (0,2,3),false,(79899/100000)⟩⟩,
   .regular ⟨.polynomial 4,[4, 113, 133, 19, 14],⟨areaIndex (0,2,7),true,(54759/500000)⟩⟩, .regular ⟨.polynomial 25,[123, 30, 122, 4, 105],⟨areaIndex (2,5,9),true,(10067/100000)⟩⟩,
   .regular ⟨.polynomial 26,[29, 0, 120, 5, 17],⟨areaIndex (2,4,9),true,(119391/1000000)⟩⟩, .regular ⟨.polynomial 27,[7, 110, 26, 118, 13],⟨areaIndex (0,4,8),true,(36103/250000)⟩⟩,
   .regular ⟨.polynomial 28,[7, 114, 1, 5, 104],⟨areaIndex (2,3,4),true,(31749/250000)⟩⟩, .regular ⟨.polynomial 7,[8, 112, 120, 16, 15],⟨areaIndex (4,5,8),true,(9397/62500)⟩⟩,
   .regular ⟨.polynomial 31,[134, 27, 131, 7, 14],⟨areaIndex (0,3,5),true,(93287/1000000)⟩⟩, .regular ⟨.polynomial 9,[0, 122, 116, 11, 131, 2, 21],⟨areaIndex (0,3,8),true,(9859/100000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(9859/100000)⟩, ⟨areaIndex (0,3,5),true,(93287/1000000)⟩, ⟨areaIndex (4,5,8),true,(9397/62500)⟩,
   ⟨areaIndex (2,3,4),true,(31749/250000)⟩, ⟨areaIndex (0,4,8),true,(36103/250000)⟩, ⟨areaIndex (2,4,9),true,(119391/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(10067/100000)⟩, ⟨areaIndex (0,2,7),true,(54759/500000)⟩, ⟨areaIndex (0,2,3),false,(79899/100000)⟩,
   ⟨areaIndex (3,4,5),true,(336017/1000000)⟩, ⟨areaIndex (0,3,4),true,(167433/500000)⟩, ⟨areaIndex (2,4,5),true,(361203/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 10,[10, 121, 120, 141, 137, 11, 23],⟨areaIndex (0,4,7),true,(185969/1000000)⟩⟩, .regular ⟨.polynomial 11,[28, 118, 116, 128, 124, 30, 110],⟨areaIndex (2,7,8),true,(17181/125000)⟩⟩,
   .regular ⟨.polynomial 12,[13, 139, 138, 26, 143, 122, 115],⟨areaIndex (3,5,7),true,(31203/250000)⟩⟩, .regular ⟨.polynomial 29,[116, 7, 126],⟨areaIndex (0,2,8),false,(643751/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[127, 2, 119],⟨areaIndex (2,4,7),true,(40431/125000)⟩⟩, .regular ⟨.polynomial 16,[126, 3, 25],⟨areaIndex (2,5,8),true,(88251/250000)⟩⟩,
   .regular ⟨.polynomial 17,[125, 123, 8],⟨areaIndex (3,4,5),true,(10511/31250)⟩⟩, .support 30 ⟨areaIndex (2,4,7), areaIndex (3,4,7), areaIndex (2,3,7), (1023/1000)⟩ [2, 24] ⟨areaIndex (2,3,7),true,(91183/500000)⟩,
   .regular ⟨.polynomial 19,[1],⟨areaIndex (2,3,5),false,(20739/31250)⟩⟩, .regular ⟨.polynomial 20,[12],⟨areaIndex (2,4,5),false,(218251/250000)⟩⟩,
   .regular ⟨.polynomial 20,[21],⟨areaIndex (2,3,4),false,(138797/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[19, 3, 148, 18, 143, 5, 128],⟨areaIndex (5,7,8),true,(123263/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(123263/1000000)⟩, ⟨areaIndex (2,3,4),false,(138797/500000)⟩, ⟨areaIndex (2,4,5),false,(218251/250000)⟩,
   ⟨areaIndex (2,3,5),false,(20739/31250)⟩, ⟨areaIndex (2,3,7),true,(91183/500000)⟩, ⟨areaIndex (3,4,5),true,(10511/31250)⟩,
   ⟨areaIndex (2,5,8),true,(88251/250000)⟩, ⟨areaIndex (2,4,7),true,(40431/125000)⟩, ⟨areaIndex (0,2,8),false,(643751/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(31203/250000)⟩, ⟨areaIndex (2,7,8),true,(17181/125000)⟩, ⟨areaIndex (0,4,7),true,(185969/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[8, 10, 25, 19, 148, 23, 14],⟨areaIndex (4,5,7),true,(103833/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[4, 10, 134, 5, 16, 3],⟨areaIndex (2,4,7),false,(142171/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[5, 11, 135, 6, 3, 123],⟨areaIndex (3,4,7),false,(444571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[5, 2, 136, 10, 5],⟨areaIndex (4,5,7),false,(114139/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,7), 8,0,4, true⟩,[2, 131, 14, 139, 28, 15],⟨areaIndex (0,4,8),true,(18257/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,4,5, false⟩,[3, 132, 15, 140, 28, 4],⟨areaIndex (4,5,8),true,(152099/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[127, 0, 135, 137, 155, 17, 151],⟨areaIndex (0,7,8),true,(107803/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[4, 134, 135, 138, 20, 155, 152],⟨areaIndex (0,5,8),true,(4653/50000)⟩⟩,
   .regular ⟨.polynomial 21,[1, 135],⟨areaIndex (0,2,4),true,(707653/1000000)⟩⟩, .regular ⟨.polynomial 22,[136, 9],⟨areaIndex (2,4,5),true,(723113/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[22, 5, 141],⟨areaIndex (0,3,4),true,(168823/500000)⟩⟩, .regular ⟨.polynomial 2,[142, 140, 5],⟨areaIndex (3,4,5),true,(338099/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(338099/1000000)⟩, ⟨areaIndex (0,3,4),true,(168823/500000)⟩, ⟨areaIndex (2,4,5),true,(723113/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(707653/1000000)⟩, ⟨areaIndex (0,5,8),true,(4653/50000)⟩, ⟨areaIndex (0,7,8),true,(107803/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(152099/1000000)⟩, ⟨areaIndex (0,4,8),true,(18257/125000)⟩, ⟨areaIndex (4,5,7),false,(114139/250000)⟩,
   ⟨areaIndex (3,4,7),false,(444571/1000000)⟩, ⟨areaIndex (2,4,7),false,(142171/250000)⟩, ⟨areaIndex (4,5,7),true,(103833/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 24,[137, 15, 165, 27, 2],⟨areaIndex (0,2,3),false,(49523/62500)⟩⟩, .regular ⟨.polynomial 4,[4, 146, 166, 20, 15],⟨areaIndex (0,2,7),true,(109841/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[156, 31, 155, 4, 138],⟨areaIndex (2,5,9),true,(25259/250000)⟩⟩, .regular ⟨.polynomial 26,[30, 0, 153, 5, 18],⟨areaIndex (2,4,9),true,(120667/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[7, 143, 27, 151, 14],⟨areaIndex (0,4,8),true,(73069/500000)⟩⟩, .regular ⟨.polynomial 28,[7, 147, 1, 5, 137],⟨areaIndex (2,3,4),true,(63939/500000)⟩⟩,
   .regular ⟨.polynomial 7,[8, 145, 153, 17, 16],⟨areaIndex (4,5,8),true,(30443/200000)⟩⟩, .regular ⟨.polynomial 31,[167, 28, 164, 7, 15],⟨areaIndex (0,3,5),true,(47147/500000)⟩⟩,
   .regular ⟨.polynomial 9,[0, 155, 149, 11, 12, 2, 22],⟨areaIndex (0,3,8),true,(99061/1000000)⟩⟩, .regular ⟨.polynomial 10,[10, 154, 153, 174, 170, 11, 24],⟨areaIndex (0,4,7),true,(93873/500000)⟩⟩,
   .regular ⟨.polynomial 11,[29, 151, 149, 161, 157, 31, 143],⟨areaIndex (2,7,8),true,(137609/1000000)⟩⟩, .regular ⟨.polynomial 12,[13, 172, 171, 27, 176, 155, 148],⟨areaIndex (3,5,7),true,(31253/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(31253/250000)⟩, ⟨areaIndex (2,7,8),true,(137609/1000000)⟩, ⟨areaIndex (0,4,7),true,(93873/500000)⟩,
   ⟨areaIndex (0,3,8),true,(99061/1000000)⟩, ⟨areaIndex (0,3,5),true,(47147/500000)⟩, ⟨areaIndex (4,5,8),true,(30443/200000)⟩,
   ⟨areaIndex (2,3,4),true,(63939/500000)⟩, ⟨areaIndex (0,4,8),true,(73069/500000)⟩, ⟨areaIndex (2,4,9),true,(120667/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(25259/250000)⟩, ⟨areaIndex (0,2,7),true,(109841/1000000)⟩, ⟨areaIndex (0,2,3),false,(49523/62500)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 29,[149, 7, 159],⟨areaIndex (0,2,8),false,(25681/40000)⟩⟩, .regular ⟨.polynomial 15,[160, 2, 152],⟨areaIndex (2,4,7),true,(323609/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[159, 3, 26],⟨areaIndex (2,5,8),true,(22117/62500)⟩⟩, .regular ⟨.polynomial 17,[158, 156, 8],⟨areaIndex (3,4,5),true,(67643/200000)⟩⟩,
   .support 30 ⟨areaIndex (2,4,7), areaIndex (3,4,7), areaIndex (2,3,7), (1023/1000)⟩ [2, 25] ⟨areaIndex (2,3,7),true,(2859/15625)⟩, .regular ⟨.polynomial 19,[1],⟨areaIndex (2,3,5),false,(132357/200000)⟩⟩,
   .regular ⟨.polynomial 20,[12],⟨areaIndex (2,4,5),false,(436061/500000)⟩⟩, .regular ⟨.polynomial 20,[21],⟨areaIndex (2,3,4),false,(276887/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[19, 3, 181, 18, 24, 5, 161],⟨areaIndex (5,7,8),true,(7727/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[8, 10, 26, 19, 181, 23, 14],⟨areaIndex (4,5,7),true,(208933/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[4, 10, 167, 5, 16, 3],⟨areaIndex (2,4,7),false,(566849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[5, 11, 168, 6, 3, 156],⟨areaIndex (3,4,7),false,(27747/62500)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(27747/62500)⟩, ⟨areaIndex (2,4,7),false,(566849/1000000)⟩, ⟨areaIndex (4,5,7),true,(208933/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(7727/62500)⟩, ⟨areaIndex (2,3,4),false,(276887/1000000)⟩, ⟨areaIndex (2,4,5),false,(436061/500000)⟩,
   ⟨areaIndex (2,3,5),false,(132357/200000)⟩, ⟨areaIndex (2,3,7),true,(2859/15625)⟩, ⟨areaIndex (3,4,5),true,(67643/200000)⟩,
   ⟨areaIndex (2,5,8),true,(22117/62500)⟩, ⟨areaIndex (2,4,7),true,(323609/1000000)⟩, ⟨areaIndex (0,2,8),false,(25681/40000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[5, 2, 169, 10, 5],⟨areaIndex (4,5,7),false,(455513/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,0,4, true⟩,[2, 164, 14, 172, 28, 15],⟨areaIndex (0,4,8),true,(146903/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,7), 8,4,5, false⟩,[3, 165, 15, 173, 28, 4],⟨areaIndex (4,5,8),true,(30583/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[160, 0, 168, 170, 188, 17, 184],⟨areaIndex (0,7,8),true,(54043/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[4, 167, 168, 171, 20, 188, 185],⟨areaIndex (0,5,8),true,(93271/1000000)⟩⟩, .regular ⟨.polynomial 21,[1, 168],⟨areaIndex (0,2,4),true,(22123/31250)⟩⟩,
   .regular ⟨.polynomial 22,[169, 9],⟨areaIndex (2,4,5),true,(361741/500000)⟩⟩, .regular ⟨.polynomial 23,[22, 5, 174],⟨areaIndex (0,3,4),true,(84741/250000)⟩⟩,
   .regular ⟨.polynomial 2,[175, 173, 5],⟨areaIndex (3,4,5),true,(67783/200000)⟩⟩, .regular ⟨.polynomial 24,[170, 15, 198, 27, 2],⟨areaIndex (0,2,3),false,(394791/500000)⟩⟩,
   .regular ⟨.polynomial 4,[4, 179, 199, 20, 15],⟨areaIndex (0,2,7),true,(11/100)⟩⟩, .regular ⟨.polynomial 25,[189, 31, 188, 4, 171],⟨areaIndex (2,5,9),true,(101233/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(101233/1000000)⟩, ⟨areaIndex (0,2,7),true,(11/100)⟩, ⟨areaIndex (0,2,3),false,(394791/500000)⟩,
   ⟨areaIndex (3,4,5),true,(67783/200000)⟩, ⟨areaIndex (0,3,4),true,(84741/250000)⟩, ⟨areaIndex (2,4,5),true,(361741/500000)⟩,
   ⟨areaIndex (0,2,4),true,(22123/31250)⟩, ⟨areaIndex (0,5,8),true,(93271/1000000)⟩, ⟨areaIndex (0,7,8),true,(54043/500000)⟩,
   ⟨areaIndex (4,5,8),true,(30583/200000)⟩, ⟨areaIndex (0,4,8),true,(146903/1000000)⟩, ⟨areaIndex (4,5,7),false,(455513/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 26,[30, 0, 186, 5, 18],⟨areaIndex (2,4,9),true,(121231/1000000)⟩⟩, .regular ⟨.polynomial 27,[7, 176, 27, 184, 14],⟨areaIndex (0,4,8),true,(146949/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[7, 180, 1, 5, 170],⟨areaIndex (2,3,4),true,(64131/500000)⟩⟩, .regular ⟨.polynomial 7,[8, 178, 186, 17, 16],⟨areaIndex (4,5,8),true,(9561/62500)⟩⟩,
   .regular ⟨.polynomial 31,[200, 28, 197, 7, 15],⟨areaIndex (0,3,5),true,(94717/1000000)⟩⟩, .regular ⟨.polynomial 9,[0, 188, 182, 11, 12, 2, 22],⟨areaIndex (0,3,8),true,(99309/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[10, 187, 186, 207, 203, 11, 24],⟨areaIndex (0,4,7),true,(5891/31250)⟩⟩, .regular ⟨.polynomial 11,[29, 184, 182, 194, 190, 31, 176],⟨areaIndex (2,7,8),true,(137667/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[13, 205, 204, 27, 209, 188, 181],⟨areaIndex (3,5,7),true,(31279/250000)⟩⟩, .regular ⟨.polynomial 29,[182, 7, 192],⟨areaIndex (0,2,8),false,(320607/500000)⟩⟩,
   .regular ⟨.polynomial 15,[193, 2, 185],⟨areaIndex (2,4,7),true,(323667/1000000)⟩⟩, .regular ⟨.polynomial 16,[192, 3, 26],⟨areaIndex (2,5,8),true,(354299/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(354299/1000000)⟩, ⟨areaIndex (2,4,7),true,(323667/1000000)⟩, ⟨areaIndex (0,2,8),false,(320607/500000)⟩,
   ⟨areaIndex (3,5,7),true,(31279/250000)⟩, ⟨areaIndex (2,7,8),true,(137667/1000000)⟩, ⟨areaIndex (0,4,7),true,(5891/31250)⟩,
   ⟨areaIndex (0,3,8),true,(99309/1000000)⟩, ⟨areaIndex (0,3,5),true,(94717/1000000)⟩, ⟨areaIndex (4,5,8),true,(9561/62500)⟩,
   ⟨areaIndex (2,3,4),true,(64131/500000)⟩, ⟨areaIndex (0,4,8),true,(146949/1000000)⟩, ⟨areaIndex (2,4,9),true,(121231/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 17,[191, 189, 8],⟨areaIndex (3,4,5),true,(10593/31250)⟩⟩, .support 30 ⟨areaIndex (2,4,7), areaIndex (3,4,7), areaIndex (2,3,7), (1023/1000)⟩ [2, 25] ⟨areaIndex (2,3,7),true,(36641/200000)⟩,
   .regular ⟨.polynomial 19,[1],⟨areaIndex (2,3,5),false,(20657/31250)⟩⟩, .regular ⟨.polynomial 20,[12],⟨areaIndex (2,4,5),false,(435869/500000)⟩⟩,
   .regular ⟨.polynomial 20,[21],⟨areaIndex (2,3,4),false,(138259/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[19, 3, 214, 18, 24, 5, 194],⟨areaIndex (5,7,8),true,(123839/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[8, 10, 26, 19, 214, 23, 14],⟨areaIndex (4,5,7),true,(41913/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[4, 10, 200, 5, 16, 3],⟨areaIndex (2,4,7),false,(566049/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[5, 11, 201, 6, 3, 189],⟨areaIndex (3,4,7),false,(443673/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[5, 2, 202, 10, 5],⟨areaIndex (4,5,7),false,(455071/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,7), 8,0,4, true⟩,[2, 197, 14, 205, 28, 15],⟨areaIndex (0,4,8),true,(147283/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,4,5, false⟩,[3, 198, 15, 206, 28, 4],⟨areaIndex (4,5,8),true,(9581/62500)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(9581/62500)⟩, ⟨areaIndex (0,4,8),true,(147283/1000000)⟩, ⟨areaIndex (4,5,7),false,(455071/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(443673/1000000)⟩, ⟨areaIndex (2,4,7),false,(566049/1000000)⟩, ⟨areaIndex (4,5,7),true,(41913/200000)⟩,
   ⟨areaIndex (5,7,8),true,(123839/1000000)⟩, ⟨areaIndex (2,3,4),false,(138259/500000)⟩, ⟨areaIndex (2,4,5),false,(435869/500000)⟩,
   ⟨areaIndex (2,3,5),false,(20657/31250)⟩, ⟨areaIndex (2,3,7),true,(36641/200000)⟩, ⟨areaIndex (3,4,5),true,(10593/31250)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[193, 0, 201, 203, 221, 17, 217],⟨areaIndex (0,7,8),true,(6763/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[4, 200, 201, 204, 20, 221, 218],⟨areaIndex (0,5,8),true,(93359/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[1, 201],⟨areaIndex (0,2,4),true,(354029/500000)⟩⟩, .regular ⟨.polynomial 22,[202, 9],⟨areaIndex (2,4,5),true,(723689/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[22, 5, 207],⟨areaIndex (0,3,4),true,(42449/125000)⟩⟩, .regular ⟨.polynomial 2,[208, 206, 5],⟨areaIndex (3,4,5),true,(10603/31250)⟩⟩,
   .regular ⟨.polynomial 24,[203, 15, 231, 27, 2],⟨areaIndex (0,2,3),false,(39419/50000)⟩⟩, .regular ⟨.polynomial 4,[4, 212, 232, 20, 15],⟨areaIndex (0,2,7),true,(110067/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[222, 31, 221, 4, 204],⟨areaIndex (2,5,9),true,(4053/40000)⟩⟩, .regular ⟨.polynomial 26,[30, 0, 219, 5, 18],⟨areaIndex (2,4,9),true,(121477/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[7, 209, 27, 217, 14],⟨areaIndex (0,4,8),true,(147303/1000000)⟩⟩, .regular ⟨.polynomial 28,[7, 213, 1, 5, 203],⟨areaIndex (2,3,4),true,(64219/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(64219/500000)⟩, ⟨areaIndex (0,4,8),true,(147303/1000000)⟩, ⟨areaIndex (2,4,9),true,(121477/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(4053/40000)⟩, ⟨areaIndex (0,2,7),true,(110067/1000000)⟩, ⟨areaIndex (0,2,3),false,(39419/50000)⟩,
   ⟨areaIndex (3,4,5),true,(10603/31250)⟩, ⟨areaIndex (0,3,4),true,(42449/125000)⟩, ⟨areaIndex (2,4,5),true,(723689/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(354029/500000)⟩, ⟨areaIndex (0,5,8),true,(93359/1000000)⟩, ⟨areaIndex (0,7,8),true,(6763/62500)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 7,[8, 211, 219, 17, 16],⟨areaIndex (4,5,8),true,(15333/100000)⟩⟩, .regular ⟨.polynomial 31,[233, 28, 230, 7, 15],⟨areaIndex (0,3,5),true,(23727/250000)⟩⟩,
   .regular ⟨.polynomial 9,[0, 221, 215, 11, 12, 2, 22],⟨areaIndex (0,3,8),true,(49709/500000)⟩⟩, .regular ⟨.polynomial 10,[10, 220, 219, 240, 236, 11, 24],⟨areaIndex (0,4,7),true,(94423/500000)⟩⟩,
   .regular ⟨.polynomial 11,[29, 217, 215, 227, 223, 31, 209],⟨areaIndex (2,7,8),true,(137693/1000000)⟩⟩, .regular ⟨.polynomial 12,[13, 238, 237, 27, 242, 221, 214],⟨areaIndex (3,5,7),true,(62581/500000)⟩⟩,
   .regular ⟨.polynomial 29,[215, 7, 225],⟨areaIndex (0,2,8),false,(32043/50000)⟩⟩, .regular ⟨.polynomial 15,[226, 2, 218],⟨areaIndex (2,4,7),true,(323693/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[225, 3, 26],⟨areaIndex (2,5,8),true,(88633/250000)⟩⟩, .regular ⟨.polynomial 17,[224, 222, 8],⟨areaIndex (3,4,5),true,(33933/100000)⟩⟩,
   .support 30 ⟨areaIndex (2,4,7), areaIndex (3,4,7), areaIndex (2,3,7), (1023/1000)⟩ [2, 25] ⟨areaIndex (2,3,7),true,(45827/250000)⟩, .regular ⟨.polynomial 19,[1],⟨areaIndex (2,3,5),false,(66067/100000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(66067/100000)⟩, ⟨areaIndex (2,3,7),true,(45827/250000)⟩, ⟨areaIndex (3,4,5),true,(33933/100000)⟩,
   ⟨areaIndex (2,5,8),true,(88633/250000)⟩, ⟨areaIndex (2,4,7),true,(323693/1000000)⟩, ⟨areaIndex (0,2,8),false,(32043/50000)⟩,
   ⟨areaIndex (3,5,7),true,(62581/500000)⟩, ⟨areaIndex (2,7,8),true,(137693/1000000)⟩, ⟨areaIndex (0,4,7),true,(94423/500000)⟩,
   ⟨areaIndex (0,3,8),true,(49709/500000)⟩, ⟨areaIndex (0,3,5),true,(23727/250000)⟩, ⟨areaIndex (4,5,8),true,(15333/100000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 20,[12],⟨areaIndex (2,4,5),false,(435781/500000)⟩⟩, .regular ⟨.polynomial 20,[21],⟨areaIndex (2,3,4),false,(276311/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[19, 3, 247, 18, 24, 5, 227],⟨areaIndex (5,7,8),true,(61967/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[8, 10, 26, 19, 247, 23, 14],⟨areaIndex (4,5,7),true,(52463/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[4, 10, 233, 5, 16, 3],⟨areaIndex (2,4,7),false,(565681/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[5, 11, 234, 6, 3, 222],⟨areaIndex (3,4,7),false,(443537/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[5, 2, 235, 10, 5],⟨areaIndex (4,5,7),false,(454869/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,0,4, true⟩,[2, 230, 14, 238, 28, 15],⟨areaIndex (0,4,8),true,(73727/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,7), 8,4,5, false⟩,[3, 231, 15, 239, 28, 4],⟨areaIndex (4,5,8),true,(153477/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[226, 0, 234, 236, 254, 17, 250],⟨areaIndex (0,7,8),true,(108261/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[4, 233, 234, 237, 20, 254, 251],⟨areaIndex (0,5,8),true,(467/5000)⟩⟩, .regular ⟨.polynomial 21,[1, 234],⟨areaIndex (0,2,4),true,(708111/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(708111/1000000)⟩, ⟨areaIndex (0,5,8),true,(467/5000)⟩, ⟨areaIndex (0,7,8),true,(108261/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(153477/1000000)⟩, ⟨areaIndex (0,4,8),true,(73727/500000)⟩, ⟨areaIndex (4,5,7),false,(454869/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(443537/1000000)⟩, ⟨areaIndex (2,4,7),false,(565681/1000000)⟩, ⟨areaIndex (4,5,7),true,(52463/250000)⟩,
   ⟨areaIndex (5,7,8),true,(61967/500000)⟩, ⟨areaIndex (2,3,4),false,(276311/1000000)⟩, ⟨areaIndex (2,4,5),false,(435781/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 22,[235, 9],⟨areaIndex (2,4,5),true,(90473/125000)⟩⟩, .regular ⟨.polynomial 23,[22, 5, 240],⟨areaIndex (0,3,4),true,(10621/31250)⟩⟩,
   .regular ⟨.polynomial 2,[241, 239, 5],⟨areaIndex (3,4,5),true,(339477/1000000)⟩⟩, .regular ⟨.polynomial 24,[236, 15, 264, 27, 2],⟨areaIndex (0,2,3),false,(787823/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[4, 245, 265, 20, 15],⟨areaIndex (0,2,7),true,(55049/500000)⟩⟩, .regular ⟨.polynomial 25,[255, 31, 254, 4, 237],⟨areaIndex (2,5,9),true,(50683/500000)⟩⟩,
   .regular ⟨.polynomial 26,[30, 0, 252, 5, 18],⟨areaIndex (2,4,9),true,(12159/100000)⟩⟩, .regular ⟨.polynomial 27,[7, 242, 27, 250, 14],⟨areaIndex (0,4,8),true,(73731/500000)⟩⟩,
   .regular ⟨.polynomial 28,[7, 246, 1, 5, 236],⟨areaIndex (2,3,4),true,(3213/25000)⟩⟩, .regular ⟨.polynomial 7,[8, 244, 252, 17, 16],⟨areaIndex (4,5,8),true,(153493/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[266, 28, 263, 7, 15],⟨areaIndex (0,3,5),true,(94997/1000000)⟩⟩, .regular ⟨.polynomial 9,[0, 254, 248, 11, 12, 2, 22],⟨areaIndex (0,3,8),true,(24867/250000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(24867/250000)⟩, ⟨areaIndex (0,3,5),true,(94997/1000000)⟩, ⟨areaIndex (4,5,8),true,(153493/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(3213/25000)⟩, ⟨areaIndex (0,4,8),true,(73731/500000)⟩, ⟨areaIndex (2,4,9),true,(12159/100000)⟩,
   ⟨areaIndex (2,5,9),true,(50683/500000)⟩, ⟨areaIndex (0,2,7),true,(55049/500000)⟩, ⟨areaIndex (0,2,3),false,(787823/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(339477/1000000)⟩, ⟨areaIndex (0,3,4),true,(10621/31250)⟩, ⟨areaIndex (2,4,5),true,(90473/125000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 10,[10, 253, 252, 273, 269, 11, 24],⟨areaIndex (0,4,7),true,(189/1000)⟩⟩, .regular ⟨.polynomial 11,[29, 250, 248, 260, 256, 31, 242],⟨areaIndex (2,7,8),true,(17213/125000)⟩⟩,
   .regular ⟨.polynomial 12,[13, 271, 270, 27, 275, 254, 247],⟨areaIndex (3,5,7),true,(62591/500000)⟩⟩, .regular ⟨.polynomial 29,[248, 7, 258],⟨areaIndex (0,2,8),false,(640701/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[259, 2, 251],⟨areaIndex (2,4,7),true,(40463/125000)⟩⟩, .regular ⟨.polynomial 16,[258, 3, 26],⟨areaIndex (2,5,8),true,(177319/500000)⟩⟩,
   .regular ⟨.polynomial 17,[257, 255, 8],⟨areaIndex (3,4,5),true,(339493/1000000)⟩⟩, .support 30 ⟨areaIndex (2,4,7), areaIndex (3,4,7), areaIndex (2,3,7), (1023/1000)⟩ [2, 25] ⟨areaIndex (2,3,7),true,(183357/1000000)⟩,
   .regular ⟨.polynomial 19,[1],⟨areaIndex (2,3,5),false,(660507/1000000)⟩⟩, .regular ⟨.polynomial 20,[12],⟨areaIndex (2,4,5),false,(21787/25000)⟩⟩,
   .regular ⟨.polynomial 20,[21],⟨areaIndex (2,3,4),false,(34527/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[19, 3, 280, 18, 24, 5, 260],⟨areaIndex (5,7,8),true,(61989/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(61989/500000)⟩, ⟨areaIndex (2,3,4),false,(34527/125000)⟩, ⟨areaIndex (2,4,5),false,(21787/25000)⟩,
   ⟨areaIndex (2,3,5),false,(660507/1000000)⟩, ⟨areaIndex (2,3,7),true,(183357/1000000)⟩, ⟨areaIndex (3,4,5),true,(339493/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(177319/500000)⟩, ⟨areaIndex (2,4,7),true,(40463/125000)⟩, ⟨areaIndex (0,2,8),false,(640701/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(62591/500000)⟩, ⟨areaIndex (2,7,8),true,(17213/125000)⟩, ⟨areaIndex (0,4,7),true,(189/1000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[8, 10, 26, 19, 280, 23, 14],⟨areaIndex (4,5,7),true,(10499/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[4, 10, 266, 5, 16, 3],⟨areaIndex (2,4,7),false,(565513/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[5, 11, 267, 6, 3, 255],⟨areaIndex (3,4,7),false,(17739/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[5, 2, 268, 10, 5],⟨areaIndex (4,5,7),false,(56847/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,7), 8,0,4, true⟩,[2, 263, 14, 271, 28, 15],⟨areaIndex (0,4,8),true,(36883/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,4,5, false⟩,[3, 264, 15, 272, 28, 4],⟨areaIndex (4,5,8),true,(153559/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[259, 0, 267, 269, 287, 17, 283],⟨areaIndex (0,7,8),true,(54143/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[4, 266, 267, 270, 20, 287, 284],⟨areaIndex (0,5,8),true,(46709/500000)⟩⟩,
   .regular ⟨.polynomial 21,[1, 267],⟨areaIndex (0,2,4),true,(88517/125000)⟩⟩, .regular ⟨.polynomial 22,[268, 9],⟨areaIndex (2,4,5),true,(180957/250000)⟩⟩,
   .regular ⟨.polynomial 23,[22, 5, 273],⟨areaIndex (0,3,4),true,(17/50)⟩⟩, .regular ⟨.polynomial 2,[274, 272, 5],⟨areaIndex (3,4,5),true,(339559/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(339559/1000000)⟩, ⟨areaIndex (0,3,4),true,(17/50)⟩, ⟨areaIndex (2,4,5),true,(180957/250000)⟩,
   ⟨areaIndex (0,2,4),true,(88517/125000)⟩, ⟨areaIndex (0,5,8),true,(46709/500000)⟩, ⟨areaIndex (0,7,8),true,(54143/500000)⟩,
   ⟨areaIndex (4,5,8),true,(153559/1000000)⟩, ⟨areaIndex (0,4,8),true,(36883/250000)⟩, ⟨areaIndex (4,5,7),false,(56847/125000)⟩,
   ⟨areaIndex (3,4,7),false,(17739/40000)⟩, ⟨areaIndex (2,4,7),false,(565513/1000000)⟩, ⟨areaIndex (4,5,7),true,(10499/50000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 24,[269, 15, 297, 27, 2],⟨areaIndex (0,2,3),false,(393783/500000)⟩⟩, .regular ⟨.polynomial 4,[4, 278, 298, 20, 15],⟨areaIndex (0,2,7),true,(3441/31250)⟩⟩,
   .regular ⟨.polynomial 25,[288, 31, 287, 4, 270],⟨areaIndex (2,5,9),true,(20277/200000)⟩⟩, .regular ⟨.polynomial 26,[30, 0, 285, 5, 18],⟨areaIndex (2,4,9),true,(60821/500000)⟩⟩,
   .regular ⟨.polynomial 27,[7, 275, 27, 283, 14],⟨areaIndex (0,4,8),true,(9221/62500)⟩⟩, .regular ⟨.polynomial 28,[7, 279, 1, 5, 269],⟨areaIndex (2,3,4),true,(128557/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[8, 277, 285, 17, 16],⟨areaIndex (4,5,8),true,(153567/1000000)⟩⟩, .regular ⟨.polynomial 31,[299, 28, 296, 7, 15],⟨areaIndex (0,3,5),true,(95037/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[0, 287, 281, 11, 12, 2, 22],⟨areaIndex (0,3,8),true,(99491/1000000)⟩⟩, .regular ⟨.polynomial 10,[10, 286, 285, 306, 302, 11, 24],⟨areaIndex (0,4,7),true,(189071/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[29, 283, 281, 293, 289, 31, 275],⟨areaIndex (2,7,8),true,(137709/1000000)⟩⟩, .regular ⟨.polynomial 12,[13, 304, 303, 27, 308, 287, 280],⟨areaIndex (3,5,7),true,(15649/125000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(15649/125000)⟩, ⟨areaIndex (2,7,8),true,(137709/1000000)⟩, ⟨areaIndex (0,4,7),true,(189071/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(99491/1000000)⟩, ⟨areaIndex (0,3,5),true,(95037/1000000)⟩, ⟨areaIndex (4,5,8),true,(153567/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(128557/1000000)⟩, ⟨areaIndex (0,4,8),true,(9221/62500)⟩, ⟨areaIndex (2,4,9),true,(60821/500000)⟩,
   ⟨areaIndex (2,5,9),true,(20277/200000)⟩, ⟨areaIndex (0,2,7),true,(3441/31250)⟩, ⟨areaIndex (0,2,3),false,(393783/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 29,[281, 7, 291],⟨areaIndex (0,2,8),false,(640627/1000000)⟩⟩, .regular ⟨.polynomial 15,[292, 2, 284],⟨areaIndex (2,4,7),true,(323709/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[291, 3, 26],⟨areaIndex (2,5,8),true,(354687/1000000)⟩⟩, .regular ⟨.polynomial 17,[290, 288, 8],⟨areaIndex (3,4,5),true,(339567/1000000)⟩⟩,
   .support 30 ⟨areaIndex (2,4,7), areaIndex (3,4,7), areaIndex (2,3,7), (1023/1000)⟩ [2, 25] ⟨areaIndex (2,3,7),true,(183379/1000000)⟩, .regular ⟨.polynomial 19,[1],⟨areaIndex (2,3,5),false,(660433/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[12],⟨areaIndex (2,4,5),false,(871443/1000000)⟩⟩, .regular ⟨.polynomial 20,[21],⟨areaIndex (2,3,4),false,(69043/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[19, 3, 313, 18, 24, 5, 293],⟨areaIndex (5,7,8),true,(61999/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[8, 10, 26, 19, 313, 23, 14],⟨areaIndex (4,5,7),true,(5251/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[4, 10, 299, 5, 16, 3],⟨areaIndex (2,4,7),false,(141359/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[5, 11, 300, 6, 3, 288],⟨areaIndex (3,4,7),false,(221723/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(221723/500000)⟩, ⟨areaIndex (2,4,7),false,(141359/250000)⟩, ⟨areaIndex (4,5,7),true,(5251/25000)⟩,
   ⟨areaIndex (5,7,8),true,(61999/500000)⟩, ⟨areaIndex (2,3,4),false,(69043/250000)⟩, ⟨areaIndex (2,4,5),false,(871443/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(660433/1000000)⟩, ⟨areaIndex (2,3,7),true,(183379/1000000)⟩, ⟨areaIndex (3,4,5),true,(339567/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(354687/1000000)⟩, ⟨areaIndex (2,4,7),true,(323709/1000000)⟩, ⟨areaIndex (0,2,8),false,(640627/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[5, 2, 301, 10, 27, 321],⟨areaIndex (0,2,7),true,(55059/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,0,4, true⟩,[2, 296, 14, 304, 28, 15],⟨areaIndex (0,4,8),true,(147567/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,7), 8,4,5, false⟩,[3, 297, 15, 305, 28, 4],⟨areaIndex (4,5,8),true,(153597/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[292, 0, 300, 302, 320, 17, 316],⟨areaIndex (0,7,8),true,(108297/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[0, 299],⟨areaIndex (0,2,4),true,(708147/1000000)⟩⟩, .regular ⟨.polynomial 22,[300, 8],⟨areaIndex (2,4,5),true,(90481/125000)⟩⟩,
   .regular ⟨.polynomial 32,[5, 323, 13],⟨areaIndex (0,2,3),true,(386497/1000000)⟩⟩, .regular ⟨.polynomial 23,[22, 5, 306],⟨areaIndex (0,3,4),true,(170029/500000)⟩⟩,
   .regular ⟨.polynomial 2,[307, 305, 5],⟨areaIndex (3,4,5),true,(339597/1000000)⟩⟩, .regular ⟨.polynomial 4,[4, 310, 330, 19, 14],⟨areaIndex (0,2,7),true,(110119/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[320, 30, 319, 4, 302],⟨areaIndex (2,5,9),true,(50697/500000)⟩⟩, .regular ⟨.polynomial 26,[29, 0, 317, 5, 17],⟨areaIndex (2,4,9),true,(60833/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(60833/500000)⟩, ⟨areaIndex (2,5,9),true,(50697/500000)⟩, ⟨areaIndex (0,2,7),true,(110119/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(339597/1000000)⟩, ⟨areaIndex (0,3,4),true,(170029/500000)⟩, ⟨areaIndex (0,2,3),true,(386497/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(90481/125000)⟩, ⟨areaIndex (0,2,4),true,(708147/1000000)⟩, ⟨areaIndex (0,7,8),true,(108297/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(153597/1000000)⟩, ⟨areaIndex (0,4,8),true,(147567/1000000)⟩, ⟨areaIndex (0,2,7),true,(55059/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 33,[5, 310, 4, 318, 16],⟨areaIndex (0,3,9),true,(30583/125000)⟩⟩, .regular ⟨.polynomial 27,[8, 308, 27, 316, 14],⟨areaIndex (0,4,8),true,(147569/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[8, 312, 2, 5, 302],⟨areaIndex (2,3,4),true,(5143/40000)⟩⟩, .regular ⟨.polynomial 7,[9, 310, 318, 17, 16],⟨areaIndex (4,5,8),true,(153601/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[8, 317, 316, 337, 333, 10, 22],⟨areaIndex (0,4,7),true,(189103/1000000)⟩⟩, .regular ⟨.polynomial 11,[27, 314, 312, 324, 320, 29, 306],⟨areaIndex (2,7,8),true,(137711/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[12, 335, 334, 25, 339, 318, 311],⟨areaIndex (3,5,7),true,(125197/1000000)⟩⟩, .regular ⟨.polynomial 29,[312, 5, 322],⟨areaIndex (0,2,8),false,(320297/500000)⟩⟩,
   .regular ⟨.polynomial 15,[323, 2, 315],⟨areaIndex (2,4,7),true,(323711/1000000)⟩⟩, .regular ⟨.polynomial 17,[320, 318, 5],⟨areaIndex (3,4,5),true,(339601/1000000)⟩⟩,
   .support 30 ⟨areaIndex (2,4,7), areaIndex (3,4,7), areaIndex (2,3,7), (1023/1000)⟩ [1, 22] ⟨areaIndex (2,3,7),true,(18339/100000)⟩, .regular ⟨.polynomial 19,[1],⟨areaIndex (2,3,5),false,(660399/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(660399/1000000)⟩, ⟨areaIndex (2,3,7),true,(18339/100000)⟩, ⟨areaIndex (3,4,5),true,(339601/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(323711/1000000)⟩, ⟨areaIndex (0,2,8),false,(320297/500000)⟩, ⟨areaIndex (3,5,7),true,(125197/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(137711/1000000)⟩, ⟨areaIndex (0,4,7),true,(189103/1000000)⟩, ⟨areaIndex (4,5,8),true,(153601/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(5143/40000)⟩, ⟨areaIndex (0,4,8),true,(147569/1000000)⟩, ⟨areaIndex (0,3,9),true,(30583/125000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 20,[9],⟨areaIndex (2,4,5),false,(34857/40000)⟩⟩, .regular ⟨.polynomial 20,[19],⟨areaIndex (2,3,4),false,(34519/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[6, 8, 22, 16, 342, 20, 10],⟨areaIndex (4,5,7),true,(105033/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[3, 8, 328, 4, 3],⟨areaIndex (2,3,7),false,(221101/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[4, 9, 329, 5, 2, 317],⟨areaIndex (3,4,7),false,(443433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[4, 2, 330, 8, 24, 350],⟨areaIndex (0,2,7),true,(110121/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, true⟩,[1, 325, 326, 329, 4, 2],⟨areaIndex (2,3,8),false,(62927/200000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(62927/200000)⟩, ⟨areaIndex (0,2,7),true,(110121/1000000)⟩, ⟨areaIndex (3,4,7),false,(443433/1000000)⟩,
   ⟨areaIndex (2,3,7),false,(221101/500000)⟩, ⟨areaIndex (4,5,7),true,(105033/500000)⟩, ⟨areaIndex (2,3,4),false,(34519/125000)⟩,
   ⟨areaIndex (2,4,5),false,(34857/40000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(110121/1000000)⟩, ⟨areaIndex (0,3,9),true,(30583/125000)⟩,
   ⟨areaIndex (0,4,7),true,(189103/1000000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,4),false,(34519/125000)⟩, ⟨areaIndex (2,3,5),false,(660399/1000000)⟩, ⟨areaIndex (2,3,8),false,(62927/200000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(323711/1000000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(339601/1000000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩]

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
  have hb19 := replay_sound hs hx hr hb18 steps18_checked
  have hb20 := replay_sound hs hx hr hb19 steps19_checked
  have hb21 := replay_sound hs hx hr hb20 steps20_checked
  have hb22 := replay_sound hs hx hr hb21 steps21_checked
  have hb23 := replay_sound hs hx hr hb22 steps22_checked
  have hb24 := replay_sound hs hx hr hb23 steps23_checked
  have hb25 := replay_sound hs hx hr hb24 steps24_checked
  have hb26 := replay_sound hs hx hr hb25 steps25_checked
  have hb27 := replay_sound hs hx hr hb26 steps26_checked
  have hsub : exported.all (state26.contains) = true := by decide +kernel
  intro e he
  exact hb27 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmpppmStage1
