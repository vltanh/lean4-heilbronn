module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmpmpmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmpmpmppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((12389/100000),(621319/1000000)), ((106151/1000000),(299233/1000000)), ((93/250),(881847/1000000)), ((416177/1000000),(907/1000)), ((106151/1000000),(299233/1000000)), ((603047/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((145031/500000),(733481/1000000)), ((183973/1000000),(329017/500000)), ((216207/500000),(907/1000)), ((171639/500000),(86201/100000)), ((278773/500000),(1)), ((119889/1000000),(591763/1000000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (2,4,7) false,
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false, Bracket.fact (4,7,9) true,
   Bracket.fact (4,8,9) true, Bracket.fact (0,2,8) true, Bracket.fact (1,4,7) false,
   Bracket.fact (1,4,8) false, Bracket.fact (1,5,7) false, Bracket.fact (1,5,8) false,
   Bracket.fact (0,2,7) true, Bracket.fact (3,5,7) true, Bracket.fact (0,8,9) false,
   Bracket.fact (2,4,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(785319601787/1000000000000)⟩, ⟨areaIndex (2,3,4),false,(869125043/1000000000)⟩, ⟨areaIndex (1,4,9),false,(893849/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(893849/1000000)⟩, ⟨areaIndex (1,2,4),false,(48481/62500)⟩, ⟨areaIndex (0,4,9),false,(877307231233/1000000000000)⟩,
   ⟨areaIndex (0,2,9),false,(76290521/125000000)⟩, ⟨areaIndex (0,1,9),false,(154545400261/250000000000)⟩, ⟨areaIndex (0,1,4),false,(299233/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(347/500)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(279/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,2,4),true,(206822965169/1000000000000)⟩,
   ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,1,4),true,(106151/1000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (785319601787/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (869125043/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (893849/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (893849/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (48481/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (877307231233/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (76290521/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (154545400261/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (299233/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (206822965169/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (106151/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,4,9)]), ((1),[(2,7,8)]), ((1),[(7,8,9)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 2 9 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,4,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (1,3,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,4,9) 8

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨1,3,4,8,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨1,4,7,8,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨4,0,2,8,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨7,0,1,8,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨7,0,4,8,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨9,0,1,4,8⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 0 7 1 2 4 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 0 7 2 4 8 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 2 4 0 1 7 8

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 2 9 0 1 4 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 7 8 0 1 4 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 7 8 1 2 3 4

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 7 8 2 3 4 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (0,1,4,9)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,1,7,8)

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (0,7,8,9)

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (1,4,8,9)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (2,4,7,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (2,4,8,9)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (4,7,8,9)

def clause27 : Clause := [(relation27.index facts false).getD []]

def terms28 : SignedPoly := [((-1),[(0,4,7),(0,1,4)]), ((1023/1000),[(0,4,7)]), ((-1023/1000),[(1,4,7)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 7) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms29 : SignedPoly := [((-1),[(0,1,8),(1,4,8)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,4)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 5) (d := 4) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation30 : Relation := .fan (0,1,8) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨1,0,4,7,8⟩

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .plucker ⟨7,0,1,2,4⟩

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨7,0,1,2,8⟩

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨7,0,1,4,8⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .plucker ⟨7,0,2,8,9⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .plucker ⟨7,1,2,8,9⟩

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 0 1 2 4 7 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   clause28_holds S hs,
   clause29_holds S hs,
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[0, 15],⟨areaIndex (7,8,9),false,(18547/100000)⟩⟩, .regular ⟨.polynomial 1,[6, 29, 10],⟨areaIndex (0,4,8),false,(126327/250000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 28, 16],⟨areaIndex (1,4,8),false,(707849/1000000)⟩⟩, .regular ⟨.polynomial 3,[3, 20, 12],⟨areaIndex (2,8,9),false,(10333/25000)⟩⟩,
   .regular ⟨.polynomial 4,[39, 26, 38, 31, 8],⟨areaIndex (0,1,9),true,(95931/1000000)⟩⟩, .regular ⟨.polynomial 5,[31, 27, 30, 28, 8],⟨areaIndex (1,8,9),true,(20247/200000)⟩⟩,
   .regular ⟨.polynomial 6,[30, 0, 28, 27, 3],⟨areaIndex (1,7,9),true,(104481/1000000)⟩⟩, .regular ⟨.polynomial 7,[42, 23, 39, 34, 13],⟨areaIndex (1,2,4),true,(27453/200000)⟩⟩,
   .regular ⟨.polynomial 8,[0, 27, 35, 28, 8],⟨areaIndex (1,2,3),true,(2461/25000)⟩⟩, .regular ⟨.polynomial 9,[7, 11, 43, 18, 40],⟨areaIndex (1,4,8),false,(159149/250000)⟩⟩,
   .regular ⟨.polynomial 10,[42, 19, 41, 27, 10],⟨areaIndex (0,4,8),true,(271049/1000000)⟩⟩, .regular ⟨.polynomial 10,[9, 11, 43, 20, 42],⟨areaIndex (2,4,8),false,(136021/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(136021/250000)⟩, ⟨areaIndex (0,4,8),true,(271049/1000000)⟩, ⟨areaIndex (1,4,8),false,(159149/250000)⟩,
   ⟨areaIndex (1,2,3),true,(2461/25000)⟩, ⟨areaIndex (1,2,4),true,(27453/200000)⟩, ⟨areaIndex (1,7,9),true,(104481/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(20247/200000)⟩, ⟨areaIndex (0,1,9),true,(95931/1000000)⟩, ⟨areaIndex (2,8,9),false,(10333/25000)⟩,
   ⟨areaIndex (1,4,8),false,(707849/1000000)⟩, ⟨areaIndex (0,4,8),false,(126327/250000)⟩, ⟨areaIndex (7,8,9),false,(18547/100000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[42, 5, 41, 33, 11],⟨areaIndex (0,1,7),true,(49511/500000)⟩⟩, .regular ⟨.polynomial 12,[43, 23, 42, 24, 12],⟨areaIndex (0,4,7),true,(186531/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[9, 23, 42, 36, 19],⟨areaIndex (1,8,9),true,(115437/500000)⟩⟩, .regular ⟨.polynomial 14,[7, 44, 31, 2, 42, 1, 17],⟨areaIndex (0,2,7),true,(110571/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[33, 45, 25, 0, 32, 46, 12],⟨areaIndex (0,4,7),true,(243811/1000000)⟩⟩, .regular ⟨.polynomial 16,[38, 49, 47, 9, 50, 35, 5],⟨areaIndex (0,1,7),true,(13313/125000)⟩⟩,
   .regular ⟨.polynomial 17,[7, 45, 51, 34, 26, 14, 8],⟨areaIndex (0,2,9),true,(74737/500000)⟩⟩, .regular ⟨.polynomial 18,[41, 49, 50, 40, 27, 18, 26],⟨areaIndex (4,7,8),true,(23807/200000)⟩⟩,
   .regular ⟨.polynomial 19,[11, 0, 40, 41, 12, 32, 23],⟨areaIndex (2,7,8),true,(99597/1000000)⟩⟩, .regular ⟨.polynomial 20,[34, 0, 37, 33, 40, 1, 22],⟨areaIndex (7,8,9),true,(19531/200000)⟩⟩,
   .regular ⟨.polynomial 21,[30, 53, 24],⟨areaIndex (0,1,9),false,(249541/500000)⟩⟩, .regular ⟨.polynomial 22,[5, 53, 44],⟨areaIndex (0,1,8),true,(36563/125000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(36563/125000)⟩, ⟨areaIndex (0,1,9),false,(249541/500000)⟩, ⟨areaIndex (7,8,9),true,(19531/200000)⟩,
   ⟨areaIndex (2,7,8),true,(99597/1000000)⟩, ⟨areaIndex (4,7,8),true,(23807/200000)⟩, ⟨areaIndex (0,2,9),true,(74737/500000)⟩,
   ⟨areaIndex (0,1,7),true,(13313/125000)⟩, ⟨areaIndex (0,4,7),true,(243811/1000000)⟩, ⟨areaIndex (0,2,7),true,(110571/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(115437/500000)⟩, ⟨areaIndex (0,4,7),true,(186531/1000000)⟩, ⟨areaIndex (0,1,7),true,(49511/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[54, 53, 2],⟨areaIndex (0,8,9),true,(56731/200000)⟩⟩, .regular ⟨.polynomial 24,[27, 10, 34],⟨areaIndex (1,4,8),false,(22799/40000)⟩⟩,
   .regular ⟨.polynomial 25,[44, 5, 6],⟨areaIndex (2,4,8),true,(19477/62500)⟩⟩, .regular ⟨.polynomial 26,[0, 27, 36],⟨areaIndex (2,8,9),false,(23793/62500)⟩⟩,
   .regular ⟨.polynomial 27,[8, 37, 6],⟨areaIndex (4,7,9),true,(30969/100000)⟩⟩, .support 28 ⟨areaIndex (0,4,7), areaIndex (0,1,4), areaIndex (1,4,7), (1023/1000)⟩ [12, 37] ⟨areaIndex (1,4,7),true,(86247/500000)⟩,
   .support 29 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [6, 4] ⟨areaIndex (0,1,4),true,(32383/250000)⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[36, 2, 60, 14, 66, 23, 58],⟨areaIndex (1,2,7),true,(24423/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[37, 41, 7, 21, 40, 9],⟨areaIndex (0,1,8),false,(381561/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[38, 42, 8, 22, 2, 35],⟨areaIndex (1,4,8),false,(496361/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,4, false⟩,[39, 43, 9, 23, 66, 34],⟨areaIndex (2,4,8),false,(213117/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, false⟩,[40, 44, 10, 24, 16, 51],⟨areaIndex (2,8,9),true,(30029/125000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(30029/125000)⟩, ⟨areaIndex (2,4,8),false,(213117/500000)⟩, ⟨areaIndex (1,4,8),false,(496361/1000000)⟩,
   ⟨areaIndex (0,1,8),false,(381561/1000000)⟩, ⟨areaIndex (1,2,7),true,(24423/250000)⟩, ⟨areaIndex (0,1,4),true,(32383/250000)⟩,
   ⟨areaIndex (1,4,7),true,(86247/500000)⟩, ⟨areaIndex (4,7,9),true,(30969/100000)⟩, ⟨areaIndex (2,8,9),false,(23793/62500)⟩,
   ⟨areaIndex (2,4,8),true,(19477/62500)⟩, ⟨areaIndex (1,4,8),false,(22799/40000)⟩, ⟨areaIndex (0,8,9),true,(56731/200000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[2, 16, 57, 6, 63, 52, 0],⟨areaIndex (2,7,9),true,(256771/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,1, false⟩,[2, 17, 16, 55, 72, 6, 13],⟨areaIndex (0,1,7),true,(72533/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,4,8, false⟩,[38, 9, 1, 56, 3, 47],⟨areaIndex (4,7,8),false,(112691/500000)⟩⟩, .regular ⟨.polynomial 0,[18, 17],⟨areaIndex (2,4,9),true,(352051/500000)⟩⟩,
   .regular ⟨.polynomial 0,[40, 19],⟨areaIndex (7,8,9),false,(178873/1000000)⟩⟩, .regular ⟨.polynomial 30,[3, 71, 62],⟨areaIndex (0,1,8),true,(165533/500000)⟩⟩,
   .regular ⟨.polynomial 30,[9, 72, 63],⟨areaIndex (0,1,7),false,(195561/1000000)⟩⟩, .regular ⟨.polynomial 31,[0, 9, 12, 64, 1],⟨areaIndex (1,4,7),false,(128407/500000)⟩⟩,
   .regular ⟨.polynomial 32,[6, 62, 27, 12, 0],⟨areaIndex (0,2,7),true,(72639/500000)⟩⟩, .regular ⟨.polynomial 33,[0, 66, 75, 13, 2],⟨areaIndex (2,7,8),true,(23109/200000)⟩⟩,
   .regular ⟨.polynomial 34,[29, 67, 76, 16, 3],⟨areaIndex (4,7,8),true,(7919/40000)⟩⟩, .regular ⟨.polynomial 34,[4, 8, 77, 17, 68],⟨areaIndex (0,4,7),false,(301441/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(301441/1000000)⟩, ⟨areaIndex (4,7,8),true,(7919/40000)⟩, ⟨areaIndex (2,7,8),true,(23109/200000)⟩,
   ⟨areaIndex (0,2,7),true,(72639/500000)⟩, ⟨areaIndex (1,4,7),false,(128407/500000)⟩, ⟨areaIndex (0,1,7),false,(195561/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(165533/500000)⟩, ⟨areaIndex (7,8,9),false,(178873/1000000)⟩, ⟨areaIndex (2,4,9),true,(352051/500000)⟩,
   ⟨areaIndex (4,7,8),false,(112691/500000)⟩, ⟨areaIndex (0,1,7),true,(72533/500000)⟩, ⟨areaIndex (2,7,9),true,(256771/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 11,[5, 7, 77, 69, 78],⟨areaIndex (1,7,9),false,(4424/15625)⟩⟩, .regular ⟨.polynomial 35,[79, 12, 78, 3, 8],⟨areaIndex (0,2,7),true,(7743/40000)⟩⟩,
   .regular ⟨.polynomial 12,[80, 21, 79, 3, 2],⟨areaIndex (7,8,9),true,(156623/1000000)⟩⟩, .regular ⟨.polynomial 36,[19, 0, 72, 14, 2],⟨areaIndex (2,7,8),true,(6919/50000)⟩⟩,
   .regular ⟨.polynomial 37,[70, 10, 5, 87, 0, 21, 9],⟨areaIndex (2,4,8),true,(68649/200000)⟩⟩, .regular ⟨.polynomial 15,[25, 5, 62, 3, 13, 83, 82],⟨areaIndex (2,4,8),false,(42031/125000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(42031/125000)⟩, ⟨areaIndex (2,4,8),true,(68649/200000)⟩, ⟨areaIndex (2,7,8),true,(6919/50000)⟩,
   ⟨areaIndex (7,8,9),true,(156623/1000000)⟩, ⟨areaIndex (0,2,7),true,(7743/40000)⟩, ⟨areaIndex (1,7,9),false,(4424/15625)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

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
  exact false_of_endpoints (l := 1) (u := 0)
    (index := areaIndex (2,4,8)) (low := (68649/200000))
    (high := (42031/125000)) hb5
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmpmpmppStage0
