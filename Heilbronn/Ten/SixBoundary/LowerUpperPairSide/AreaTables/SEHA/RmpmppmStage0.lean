module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmpmppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmppmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(608703/1000000)), ((21139/200000),(589857/1000000)), ((514613/1000000),(881577/1000000)), ((491079/1000000),(907/1000)), ((514613/1000000),(881577/1000000)), ((12779/25000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((35059/100000),(788577/1000000)), ((303163/1000000),(375467/500000)), ((6963/50000),(577247/1000000)), ((324983/1000000),(773197/1000000)), ((71/100),(1)), ((119863/1000000),(240783/500000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,8,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) true,
   Bracket.fact (1,4,7) false, Bracket.fact (0,4,7) false, Bracket.fact (1,3,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (4,8,9) true, Bracket.fact (4,7,9) true,
   Bracket.fact (1,4,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (0,5,7),false,(694055795049/1000000000000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,1,4),false,(19185695979/25000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩,
   ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,7) false false
      [((1),[5, 8]), ((-1),[0, 8])] (694055795049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (19185695979/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,4,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (2,4,5) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,0,2,5,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨7,1,2,4,5⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨8,0,3,4,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨9,0,2,3,4⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 0 8 2 4 5 7

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 2 4 0 3 5 7

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 5 8 0 2 4 7

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 7 8 0 2 4 9

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .affine (0,2,4,7)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,2,4,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,3,4,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (1,2,4,7)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (2,4,5,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (2,4,7,8)

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (2,5,7,8)

def clause20 : Clause := [(relation20.index facts false).getD []]

def terms21 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[(0,5,7),(2,5,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,2,5)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms24 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation26 : Relation := .fan (0,3,4) 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (1,2,4) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (3,8,9) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (4,8,9) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨8,0,3,4,5⟩

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 2 4 3 5 7 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 7 9 0 3 4 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (0,5,7,8)

def clause33 : Clause := [(relation33.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   clause21_holds S hbox hs,
   clause22_holds S hbox hs,
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[5, 32, 19],⟨areaIndex (0,2,7),false,(509577/1000000)⟩⟩, .regular ⟨.polynomial 1,[4, 32, 10],⟨areaIndex (0,8,9),false,(508137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[2, 21, 19],⟨areaIndex (4,5,7),false,(509577/1000000)⟩⟩, .regular ⟨.polynomial 3,[42, 36, 41, 40, 9],⟨areaIndex (0,2,5),true,(95371/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[43, 22, 41, 30, 5],⟨areaIndex (0,2,9),true,(23583/250000)⟩⟩, .regular ⟨.polynomial 5,[42, 22, 1, 24, 5],⟨areaIndex (0,2,7),true,(3589/15625)⟩⟩,
   .regular ⟨.polynomial 6,[39, 25, 38, 26, 11],⟨areaIndex (4,5,7),true,(114723/500000)⟩⟩, .regular ⟨.polynomial 7,[32, 24, 31, 26, 4],⟨areaIndex (1,2,7),true,(101837/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[42, 17, 39, 19, 6],⟨areaIndex (3,4,8),true,(51063/500000)⟩⟩, .regular ⟨.polynomial 9,[4, 22, 39, 30, 13],⟨areaIndex (2,4,9),true,(93141/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[30, 37, 27, 41, 29, 38, 7],⟨areaIndex (0,2,8),true,(194549/1000000)⟩⟩, .regular ⟨.polynomial 11,[47, 30, 40, 34, 46, 31, 16],⟨areaIndex (3,5,7),true,(70061/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(70061/500000)⟩, ⟨areaIndex (0,2,8),true,(194549/1000000)⟩, ⟨areaIndex (2,4,9),true,(93141/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(51063/500000)⟩, ⟨areaIndex (1,2,7),true,(101837/1000000)⟩, ⟨areaIndex (4,5,7),true,(114723/500000)⟩,
   ⟨areaIndex (0,2,7),true,(3589/15625)⟩, ⟨areaIndex (0,2,9),true,(23583/250000)⟩, ⟨areaIndex (0,2,5),true,(95371/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(509577/1000000)⟩, ⟨areaIndex (0,8,9),false,(508137/1000000)⟩, ⟨areaIndex (0,2,7),false,(509577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[49, 20, 31, 40, 44, 28, 11],⟨areaIndex (4,5,8),true,(194549/1000000)⟩⟩, .regular ⟨.polynomial 13,[50, 20, 3, 40, 8, 23, 16],⟨areaIndex (2,7,8),true,(93141/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[19, 8, 33],⟨areaIndex (0,4,7),false,(558881/1000000)⟩⟩, .regular ⟨.polynomial 15,[20, 4, 46],⟨areaIndex (2,4,8),false,(148507/250000)⟩⟩,
   .regular ⟨.polynomial 16,[50, 47, 7],⟨areaIndex (0,3,4),true,(144063/500000)⟩⟩, .regular ⟨.polynomial 17,[9, 42, 36],⟨areaIndex (1,2,4),true,(287837/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[18, 37, 11],⟨areaIndex (2,5,7),false,(559131/1000000)⟩⟩, .regular ⟨.polynomial 19,[38, 5, 29],⟨areaIndex (2,4,8),true,(279141/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[36, 6, 28],⟨areaIndex (2,5,7),true,(279141/1000000)⟩⟩, .regular ⟨.polynomial 21,[41],⟨areaIndex (2,4,9),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 22,[35],⟨areaIndex (4,5,9),false,(787137/1000000)⟩⟩, .support 23 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [52, 4] ⟨areaIndex (0,2,5),true,(126509/1000000)⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(126509/1000000)⟩, ⟨areaIndex (4,5,9),false,(787137/1000000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩,
   ⟨areaIndex (2,5,7),true,(279141/1000000)⟩, ⟨areaIndex (2,4,8),true,(279141/1000000)⟩, ⟨areaIndex (2,5,7),false,(559131/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(287837/1000000)⟩, ⟨areaIndex (0,3,4),true,(144063/500000)⟩, ⟨areaIndex (2,4,8),false,(148507/250000)⟩,
   ⟨areaIndex (0,4,7),false,(558881/1000000)⟩, ⟨areaIndex (2,7,8),true,(93141/1000000)⟩, ⟨areaIndex (4,5,8),true,(194549/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[46],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 25,[45],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,2,5, false⟩,[31, 45, 58, 20, 2, 26],⟨areaIndex (2,5,7),false,(62029/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,4,9, true⟩,[32, 46, 59, 21, 57, 17],⟨areaIndex (4,7,9),true,(102689/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[13, 38, 55, 59, 67, 10, 20],⟨areaIndex (1,2,8),true,(31723/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[31, 37, 56, 57, 12, 44, 43],⟨areaIndex (3,4,8),true,(23829/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[30, 23, 9, 49, 67, 6],⟨areaIndex (0,2,7),true,(58273/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[31, 18, 47, 11, 5, 6],⟨areaIndex (3,4,8),false,(6843/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,4,9, false⟩,[32, 19, 48, 12, 10, 9],⟨areaIndex (4,8,9),false,(298961/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[17, 43, 19, 52, 54, 46, 44],⟨areaIndex (3,7,9),true,(122119/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[7, 42, 20, 50, 56, 22],⟨areaIndex (3,5,8),true,(39081/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[2, 42, 7, 45, 17, 6, 61],⟨areaIndex (1,2,7),true,(1033/8000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(1033/8000)⟩, ⟨areaIndex (3,5,8),true,(39081/250000)⟩, ⟨areaIndex (3,7,9),true,(122119/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(298961/500000)⟩, ⟨areaIndex (3,4,8),false,(6843/25000)⟩, ⟨areaIndex (0,2,7),true,(58273/250000)⟩,
   ⟨areaIndex (3,4,8),true,(23829/200000)⟩, ⟨areaIndex (1,2,8),true,(31723/250000)⟩, ⟨areaIndex (4,7,9),true,(102689/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(62029/125000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 26,[70, 67, 6],⟨areaIndex (0,3,4),true,(61029/200000)⟩⟩, .regular ⟨.polynomial 27,[1, 62, 56],⟨areaIndex (1,2,4),true,(2521/8000)⟩⟩,
   .regular ⟨.polynomial 28,[50, 4, 45],⟨areaIndex (3,8,9),true,(308119/1000000)⟩⟩, .regular ⟨.polynomial 29,[49, 11, 46],⟨areaIndex (4,8,9),true,(288689/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[79, 30, 77, 66, 41],⟨areaIndex (0,2,9),true,(94349/1000000)⟩⟩, .regular ⟨.polynomial 30,[75, 28, 72, 6, 9],⟨areaIndex (0,5,8),true,(119213/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[76, 2, 73, 3, 10],⟨areaIndex (0,8,9),true,(202773/1000000)⟩⟩, .regular ⟨.polynomial 9,[2, 56, 73, 64, 47],⟨areaIndex (2,4,9),true,(93143/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[52, 67, 56, 64, 9, 63, 28],⟨areaIndex (3,5,7),true,(30333/200000)⟩⟩, .regular ⟨.polynomial 12,[82, 53, 64, 3, 77, 61, 44],⟨areaIndex (4,5,8),true,(199333/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[83, 53, 2, 73, 5, 56, 49],⟨areaIndex (2,7,8),true,(93143/1000000)⟩⟩, .regular ⟨.polynomial 32,[10, 54, 78, 13, 81, 19, 15],⟨areaIndex (0,7,9),true,(90029/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(90029/500000)⟩, ⟨areaIndex (2,7,8),true,(93143/1000000)⟩, ⟨areaIndex (4,5,8),true,(199333/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(30333/200000)⟩, ⟨areaIndex (2,4,9),true,(93143/1000000)⟩, ⟨areaIndex (0,8,9),true,(202773/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(119213/1000000)⟩, ⟨areaIndex (0,2,9),true,(94349/1000000)⟩, ⟨areaIndex (4,8,9),true,(288689/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(308119/1000000)⟩, ⟨areaIndex (1,2,4),true,(2521/8000)⟩, ⟨areaIndex (0,3,4),true,(61029/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 33,[6, 75, 56],⟨areaIndex (0,5,7),true,(305213/1000000)⟩⟩, .regular ⟨.polynomial 20,[65, 2, 57],⟨areaIndex (2,5,7),true,(279143/1000000)⟩⟩,
   .support 23 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [1, 23] ⟨areaIndex (0,2,5),true,(157161/1000000)⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,2,5, false⟩,[56, 70, 83, 20, 0, 51],⟨areaIndex (2,5,7),false,(246499/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[55, 24, 4, 84, 91, 14, 78],⟨areaIndex (1,2,7),true,(69221/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,4, true⟩,[56, 13, 10, 84, 58, 9],⟨areaIndex (2,4,8),false,(575479/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[56, 62, 81, 12, 17, 69, 68],⟨areaIndex (3,4,8),true,(60713/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[55, 48, 5, 74, 92, 4],⟨areaIndex (0,2,7),true,(236327/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[2, 66, 9, 75, 77, 69, 17],⟨areaIndex (3,7,9),true,(31941/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[5, 65, 10, 73, 79, 12],⟨areaIndex (3,5,8),true,(159527/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[92, 89, 3],⟨areaIndex (0,3,4),true,(153713/500000)⟩⟩, .regular ⟨.polynomial 27,[6, 84, 78],⟨areaIndex (1,2,4),true,(162221/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(162221/500000)⟩, ⟨areaIndex (0,3,4),true,(153713/500000)⟩, ⟨areaIndex (3,5,8),true,(159527/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(31941/250000)⟩, ⟨areaIndex (0,2,7),true,(236327/1000000)⟩, ⟨areaIndex (3,4,8),true,(60713/500000)⟩,
   ⟨areaIndex (2,4,8),false,(575479/1000000)⟩, ⟨areaIndex (1,2,7),true,(69221/500000)⟩, ⟨areaIndex (2,5,7),false,(246499/500000)⟩,
   ⟨areaIndex (0,2,5),true,(157161/1000000)⟩, ⟨areaIndex (2,5,7),true,(279143/1000000)⟩, ⟨areaIndex (0,5,7),true,(305213/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 28,[72, 3, 67],⟨areaIndex (3,8,9),true,(78441/250000)⟩⟩, .regular ⟨.polynomial 30,[95, 15, 92, 3, 29],⟨areaIndex (0,5,8),true,(121927/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[96, 22, 93, 1, 30],⟨areaIndex (0,8,9),true,(204691/1000000)⟩⟩, .regular ⟨.polynomial 31,[71, 86, 75, 83, 5, 82, 9],⟨areaIndex (3,5,7),true,(157071/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[101, 72, 83, 2, 96, 80, 63],⟨areaIndex (4,5,8),true,(49957/250000)⟩⟩, .regular ⟨.polynomial 32,[6, 72, 96, 8, 99, 37, 33],⟨areaIndex (0,7,9),true,(182751/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[4, 93, 74],⟨areaIndex (0,5,7),true,(307927/1000000)⟩⟩, .support 23 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [0, 15] ⟨areaIndex (0,2,5),true,(39883/250000)⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,2,5, false⟩,[73, 87, 100, 12, 0, 68],⟨areaIndex (2,5,7),false,(123187/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[72, 41, 3, 101, 108, 9, 95],⟨areaIndex (1,2,7),true,(2204/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,4, true⟩,[73, 30, 7, 101, 75, 26],⟨areaIndex (2,4,8),false,(573557/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[73, 79, 98, 9, 12, 86, 85],⟨areaIndex (3,4,8),true,(30433/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(30433/250000)⟩, ⟨areaIndex (2,4,8),false,(573557/1000000)⟩, ⟨areaIndex (1,2,7),true,(2204/15625)⟩,
   ⟨areaIndex (2,5,7),false,(123187/250000)⟩, ⟨areaIndex (0,2,5),true,(39883/250000)⟩, ⟨areaIndex (0,5,7),true,(307927/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(182751/1000000)⟩, ⟨areaIndex (4,5,8),true,(49957/250000)⟩, ⟨areaIndex (3,5,7),true,(157071/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(204691/1000000)⟩, ⟨areaIndex (0,5,8),true,(121927/1000000)⟩, ⟨areaIndex (3,8,9),true,(78441/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[72, 65, 22, 91, 109, 4],⟨areaIndex (0,2,7),true,(236577/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[2, 83, 26, 92, 94, 86, 12],⟨areaIndex (3,7,9),true,(32199/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[5, 82, 27, 90, 96, 10],⟨areaIndex (3,5,8),true,(40157/250000)⟩⟩, .regular ⟨.polynomial 26,[109, 106, 3],⟨areaIndex (0,3,4),true,(76933/250000)⟩⟩,
   .regular ⟨.polynomial 27,[6, 101, 95],⟨areaIndex (1,2,4),true,(20441/62500)⟩⟩, .regular ⟨.polynomial 28,[89, 3, 84],⟨areaIndex (3,8,9),true,(78699/250000)⟩⟩,
   .regular ⟨.polynomial 30,[112, 13, 109, 3, 46],⟨areaIndex (0,5,8),true,(122469/1000000)⟩⟩, .regular ⟨.polynomial 8,[113, 39, 110, 1, 47],⟨areaIndex (0,8,9),true,(102521/500000)⟩⟩,
   .regular ⟨.polynomial 31,[88, 103, 92, 100, 5, 99, 9],⟨areaIndex (3,5,7),true,(9861/62500)⟩⟩, .regular ⟨.polynomial 12,[118, 89, 100, 2, 113, 97, 80],⟨areaIndex (4,5,8),true,(199927/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[6, 89, 113, 8, 116, 54, 50],⟨areaIndex (0,7,9),true,(91603/500000)⟩⟩, .regular ⟨.polynomial 33,[4, 110, 91],⟨areaIndex (0,5,7),true,(308469/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(308469/1000000)⟩, ⟨areaIndex (0,7,9),true,(91603/500000)⟩, ⟨areaIndex (4,5,8),true,(199927/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(9861/62500)⟩, ⟨areaIndex (0,8,9),true,(102521/500000)⟩, ⟨areaIndex (0,5,8),true,(122469/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(78699/250000)⟩, ⟨areaIndex (1,2,4),true,(20441/62500)⟩, ⟨areaIndex (0,3,4),true,(76933/250000)⟩,
   ⟨areaIndex (3,5,8),true,(40157/250000)⟩, ⟨areaIndex (3,7,9),true,(32199/250000)⟩, ⟨areaIndex (0,2,7),true,(236577/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.support 23 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [0, 15] ⟨areaIndex (0,2,5),true,(9993/62500)⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,2,5, false⟩,[90, 104, 117, 12, 0, 85],⟨areaIndex (2,5,7),false,(49271/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[89, 58, 3, 118, 125, 9, 112],⟨areaIndex (1,2,7),true,(3543/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,4, true⟩,[90, 47, 7, 118, 92, 43],⟨areaIndex (2,4,8),false,(286603/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[90, 96, 115, 9, 12, 103, 102],⟨areaIndex (3,4,8),true,(121773/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[89, 82, 39, 108, 126, 4],⟨areaIndex (0,2,7),true,(47323/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[2, 100, 43, 109, 111, 103, 12],⟨areaIndex (3,7,9),true,(25797/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[5, 99, 44, 107, 113, 10],⟨areaIndex (3,5,8),true,(80387/500000)⟩⟩,
   .regular ⟨.polynomial 26,[126, 123, 3],⟨areaIndex (0,3,4),true,(307773/1000000)⟩⟩, .regular ⟨.polynomial 27,[6, 118, 112],⟨areaIndex (1,2,4),true,(8193/25000)⟩⟩,
   .regular ⟨.polynomial 28,[106, 3, 101],⟨areaIndex (3,8,9),true,(62997/200000)⟩⟩, .regular ⟨.polynomial 30,[129, 13, 126, 3, 63],⟨areaIndex (0,5,8),true,(15319/125000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(15319/125000)⟩, ⟨areaIndex (3,8,9),true,(62997/200000)⟩, ⟨areaIndex (1,2,4),true,(8193/25000)⟩,
   ⟨areaIndex (0,3,4),true,(307773/1000000)⟩, ⟨areaIndex (3,5,8),true,(80387/500000)⟩, ⟨areaIndex (3,7,9),true,(25797/200000)⟩,
   ⟨areaIndex (0,2,7),true,(47323/200000)⟩, ⟨areaIndex (3,4,8),true,(121773/1000000)⟩, ⟨areaIndex (2,4,8),false,(286603/500000)⟩,
   ⟨areaIndex (1,2,7),true,(3543/25000)⟩, ⟨areaIndex (2,5,7),false,(49271/100000)⟩, ⟨areaIndex (0,2,5),true,(9993/62500)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 8,[130, 56, 127, 1, 64],⟨areaIndex (0,8,9),true,(102553/500000)⟩⟩, .regular ⟨.polynomial 31,[105, 120, 109, 117, 5, 116, 9],⟨areaIndex (3,5,7),true,(19737/125000)⟩⟩,
   .regular ⟨.polynomial 12,[135, 106, 117, 2, 130, 114, 97],⟨areaIndex (4,5,8),true,(99971/500000)⟩⟩, .regular ⟨.polynomial 32,[6, 106, 130, 8, 133, 71, 67],⟨areaIndex (0,7,9),true,(45821/250000)⟩⟩,
   .regular ⟨.polynomial 33,[4, 127, 108],⟨areaIndex (0,5,7),true,(38569/125000)⟩⟩, .support 23 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [0, 15] ⟨areaIndex (0,2,5),true,(159943/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,2,5, false⟩,[107, 121, 134, 12, 0, 102],⟨areaIndex (2,5,7),false,(98541/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[106, 75, 3, 135, 142, 9, 129],⟨areaIndex (1,2,7),true,(141879/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,4, true⟩,[107, 64, 7, 135, 109, 60],⟨areaIndex (2,4,8),false,(286571/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[107, 113, 132, 9, 12, 120, 119],⟨areaIndex (3,4,8),true,(60889/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[1, 116, 59, 125, 127, 119, 11],⟨areaIndex (3,7,9),true,(6451/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[4, 115, 60, 123, 129, 9],⟨areaIndex (3,5,8),true,(80399/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(80399/500000)⟩, ⟨areaIndex (3,7,9),true,(6451/50000)⟩, ⟨areaIndex (3,4,8),true,(60889/500000)⟩,
   ⟨areaIndex (2,4,8),false,(286571/500000)⟩, ⟨areaIndex (1,2,7),true,(141879/1000000)⟩, ⟨areaIndex (2,5,7),false,(98541/200000)⟩,
   ⟨areaIndex (0,2,5),true,(159943/1000000)⟩, ⟨areaIndex (0,5,7),true,(38569/125000)⟩, ⟨areaIndex (0,7,9),true,(45821/250000)⟩,
   ⟨areaIndex (4,5,8),true,(99971/500000)⟩, ⟨areaIndex (3,5,7),true,(19737/125000)⟩, ⟨areaIndex (0,8,9),true,(102553/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 26,[142, 139, 2],⟨areaIndex (0,3,4),true,(153889/500000)⟩⟩, .regular ⟨.polynomial 27,[5, 134, 128],⟨areaIndex (1,2,4),true,(327879/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[122, 3, 117],⟨areaIndex (3,8,9),true,(15751/50000)⟩⟩, .regular ⟨.polynomial 30,[145, 12, 142, 3, 79],⟨areaIndex (0,5,8),true,(61283/500000)⟩⟩,
   .regular ⟨.polynomial 8,[146, 72, 143, 1, 80],⟨areaIndex (0,8,9),true,(102559/500000)⟩⟩, .regular ⟨.polynomial 32,[4, 120, 144, 6, 147, 85, 81],⟨areaIndex (0,7,9),true,(183297/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[117, 86, 0, 146, 153, 4, 140],⟨areaIndex (1,2,7),true,(28383/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,4, true⟩,[118, 75, 2, 146, 120, 71],⟨areaIndex (2,4,8),false,(57313/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[118, 124, 143, 4, 7, 131, 130],⟨areaIndex (3,4,8),true,(121779/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[1, 127, 70, 136, 138, 130, 6],⟨areaIndex (3,7,9),true,(64513/500000)⟩⟩,
   .regular ⟨.polynomial 26,[152, 149, 1],⟨areaIndex (0,3,4),true,(307779/1000000)⟩⟩, .regular ⟨.polynomial 27,[4, 144, 138],⟨areaIndex (1,2,4),true,(65583/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(65583/200000)⟩, ⟨areaIndex (0,3,4),true,(307779/1000000)⟩, ⟨areaIndex (3,7,9),true,(64513/500000)⟩,
   ⟨areaIndex (3,4,8),true,(121779/1000000)⟩, ⟨areaIndex (2,4,8),false,(57313/100000)⟩, ⟨areaIndex (1,2,7),true,(28383/200000)⟩,
   ⟨areaIndex (0,7,9),true,(183297/1000000)⟩, ⟨areaIndex (0,8,9),true,(102559/500000)⟩, ⟨areaIndex (0,5,8),true,(61283/500000)⟩,
   ⟨areaIndex (3,8,9),true,(15751/50000)⟩, ⟨areaIndex (1,2,4),true,(327879/1000000)⟩, ⟨areaIndex (0,3,4),true,(153889/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 32,[1, 127, 151, 2, 154, 92, 88],⟨areaIndex (0,7,9),true,(1833/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[124, 93, 0, 153, 160, 1, 147],⟨areaIndex (1,2,7),true,(35481/250000)⟩⟩,
   .regular ⟨.polynomial 27,[0, 147, 141],⟨areaIndex (1,2,4),true,(81981/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[126, 95, 2, 155, 162, 0, 149],⟨areaIndex (1,2,7),true,(5677/40000)⟩⟩,
   .regular ⟨.polynomial 27,[0, 149, 143],⟨areaIndex (1,2,4),true,(13117/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[128, 97, 4, 157, 164, 0, 151],⟨areaIndex (1,2,7),true,(70963/500000)⟩⟩,
   .regular ⟨.polynomial 27,[0, 151, 145],⟨areaIndex (1,2,4),true,(163963/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(163963/500000)⟩, ⟨areaIndex (1,2,7),true,(70963/500000)⟩, ⟨areaIndex (1,2,4),true,(13117/40000)⟩,
   ⟨areaIndex (1,2,7),true,(5677/40000)⟩, ⟨areaIndex (1,2,4),true,(81981/250000)⟩, ⟨areaIndex (1,2,7),true,(35481/250000)⟩,
   ⟨areaIndex (0,7,9),true,(1833/10000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(163963/500000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hbox hs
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
  have hsub : exported.all (state10.contains) = true := by decide +kernel
  intro e he
  exact hb11 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmppmStage0
