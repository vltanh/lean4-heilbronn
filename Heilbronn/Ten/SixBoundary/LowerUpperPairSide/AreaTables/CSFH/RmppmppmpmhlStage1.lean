module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmppmpmHL-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmhlStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((379167/1000000),(149427/250000)), ((74899/500000),(201211/500000)), ((320889/500000),(440367/500000)), ((51/80),(907/1000)), ((320889/500000),(440367/500000)), ((781459/1000000),(1)), ((85907/500000),(74071/125000)), ((63617/500000),(236931/500000)), ((49609/100000),(393867/500000)), ((61611/250000),(17849/31250)), ((76787/500000),(70551/200000)), ((648513/1000000),(446359/500000)), ((158913/200000),(1)), ((127233/1000000),(466123/1000000))]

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
   Bracket.fact (4,5,9) true, Bracket.fact (3,4,5) true, Bracket.fact (0,1,6) true,
   Bracket.fact (1,2,6) true, Bracket.fact (2,6,9) false, Bracket.fact (3,6,9) true,
   Bracket.fact (3,4,6) true, Bracket.fact (4,5,6) true, Bracket.fact (0,5,6) false,
   Bracket.fact (2,5,6) true, Bracket.fact (0,1,7) true, Bracket.fact (1,2,7) true,
   Bracket.fact (2,7,9) false, Bracket.fact (3,7,9) true, Bracket.fact (3,4,7) true,
   Bracket.fact (4,5,7) true, Bracket.fact (0,5,7) false, Bracket.fact (2,5,7) false,
   Bracket.fact (2,3,7) true, Bracket.fact (0,1,8) true, Bracket.fact (1,2,8) true,
   Bracket.fact (2,8,9) false, Bracket.fact (3,8,9) true, Bracket.fact (3,4,8) true,
   Bracket.fact (4,5,8) true, Bracket.fact (0,5,8) false, Bracket.fact (2,5,8) false,
   Bracket.fact (2,3,8) true, Bracket.fact (2,3,6) true, Bracket.fact (0,7,8) true,
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true,
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false,
   Bracket.fact (1,3,6) true, Bracket.fact (1,6,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (6,7,8) true, Bracket.fact (0,3,6) false,
   Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true,
   Bracket.fact (3,5,6) true, Bracket.fact (3,6,8) false, Bracket.fact (4,6,8) false,
   Bracket.fact (4,6,9) true, Bracket.fact (1,7,9) false, Bracket.fact (5,6,9) true,
   Bracket.fact (2,6,7) false, Bracket.fact (2,6,8) false, Bracket.fact (5,6,7) true,
   Bracket.fact (5,6,8) true, Bracket.fact (6,8,9) false, Bracket.fact (1,5,6) false,
   Bracket.fact (0,6,9) true, Bracket.fact (0,6,7) true, Bracket.fact (1,6,7) false,
   Bracket.fact (3,6,7) true, Bracket.fact (4,6,7) true, Bracket.fact (6,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(159774491/200000000)⟩, ⟨areaIndex (1,5,8),false,(84171092741/250000000000)⟩, ⟨areaIndex (1,3,9),false,(331479731467/500000000000)⟩,
   ⟨areaIndex (1,2,3),false,(82869869/125000000)⟩, ⟨areaIndex (0,5,9),false,(620833/1000000)⟩, ⟨areaIndex (0,3,5),false,(620833/1000000)⟩,
   ⟨areaIndex (0,2,4),false,(440367/500000)⟩, ⟨areaIndex (0,2,3),false,(108763997541/125000000000)⟩, ⟨areaIndex (0,1,2),false,(13652696709/31250000000)⟩,
   ⟨areaIndex (6,7,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,6,7),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,6,7),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,4),true,(59633/500000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,6),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(361763365651/500000000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,6,7),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(16236002459/125000000000)⟩,
   ⟨areaIndex (0,2,4),true,(320889/500000)⟩, ⟨areaIndex (0,1,7),true,(279/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(16817029033/50000000000)⟩, ⟨areaIndex (0,1,3),true,(208932383367/500000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (159774491/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,8) false false
      [((1),[1, 11]), ((1),[5, 10]), ((-1),[1, 5])] (84171092741/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (331479731467/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (82869869/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (620833/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (620833/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (440367/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (108763997541/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (13652696709/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (59633/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (361763365651/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (16236002459/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (320889/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (16817029033/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (208932383367/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨9,0,3,5,7⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .six 1 3 0 5 7 9

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .six 1 3 5 6 7 9

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .six 1 7 0 2 3 4

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .six 5 8 0 1 3 7

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 5 8 0 1 4 7

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .affine (0,3,7,9)

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .affine (0,5,7,9)

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .affine (5,6,7,9)

def clause9 : Clause := [(relation9.index facts false).getD []]

def terms10 : SignedPoly := [((1),[(0,1,7),(0,1,2)]), ((-1023/1000),[(0,1,7)]), ((1023/1000),[(0,2,7)])]

def clause10 : Clause := [(terms10.index facts).getD []]

theorem clause10_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause10).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms10 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 7) (c := 9) (d := 2) (e := 1) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms10,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms11 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause11 : Clause := [(terms11.index facts).getD []]

theorem clause11_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause11).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms11 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms11,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation12 : Relation := .fan (0,3,9) 7

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 6 7 2 3 4 5

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .affine (2,4,6,7)

def clause14 : Clause := [(relation14.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   clause10_holds S hs,
   clause11_holds S hs,
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[29, 10, 25, 16, 0],⟨areaIndex (1,5,8),true,(8251/50000)⟩⟩, .regular ⟨.polynomial 0,[30, 11, 26, 17, 2],⟨areaIndex (3,5,9),true,(391553/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[39, 13, 35, 0, 6],⟨areaIndex (3,7,9),true,(100447/1000000)⟩⟩, .regular ⟨.polynomial 2,[14, 46, 36, 32, 38, 30, 5],⟨areaIndex (0,5,7),true,(49813/250000)⟩⟩,
   .regular ⟨.polynomial 3,[13, 33, 15, 32, 17, 31, 6],⟨areaIndex (5,6,7),true,(1921/12500)⟩⟩, .regular ⟨.polynomial 4,[29, 45, 43, 36, 44, 32, 12],⟨areaIndex (1,4,7),true,(1509/12500)⟩⟩,
   .regular ⟨.polynomial 5,[49, 18, 33, 42, 46, 22, 7],⟨areaIndex (0,3,7),true,(109089/500000)⟩⟩, .regular ⟨.polynomial 6,[49, 19, 1, 43, 47, 21, 8],⟨areaIndex (0,4,7),true,(50829/250000)⟩⟩,
   .regular ⟨.polynomial 7,[1, 41, 5],⟨areaIndex (0,3,9),true,(3293/8000)⟩⟩, .regular ⟨.polynomial 8,[5, 42, 20],⟨areaIndex (0,5,9),true,(96313/250000)⟩⟩,
   .regular ⟨.polynomial 9,[5, 21, 19],⟨areaIndex (5,6,9),true,(2123/6250)⟩⟩, .support 10 ⟨areaIndex (0,1,7), areaIndex (0,1,2), areaIndex (0,2,7), (1023/1000)⟩ [51, 19] ⟨areaIndex (0,2,7),true,(159849/1000000)⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(159849/1000000)⟩, ⟨areaIndex (5,6,9),true,(2123/6250)⟩, ⟨areaIndex (0,5,9),true,(96313/250000)⟩,
   ⟨areaIndex (0,3,9),true,(3293/8000)⟩, ⟨areaIndex (0,4,7),true,(50829/250000)⟩, ⟨areaIndex (0,3,7),true,(109089/500000)⟩,
   ⟨areaIndex (1,4,7),true,(1509/12500)⟩, ⟨areaIndex (5,6,7),true,(1921/12500)⟩, ⟨areaIndex (0,5,7),true,(49813/250000)⟩,
   ⟨areaIndex (3,7,9),true,(100447/1000000)⟩, ⟨areaIndex (3,5,9),true,(391553/1000000)⟩, ⟨areaIndex (1,5,8),true,(8251/50000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[30],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[19, 33, 5, 1, 4, 35, 30],⟨areaIndex (3,7,9),true,(31661/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[18, 25, 47, 10, 58, 46, 44],⟨areaIndex (1,2,7),true,(60431/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,5, true⟩,[19, 26, 48, 11, 20, 15],⟨areaIndex (3,5,7),false,(652533/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[19, 39, 43, 1, 58, 55, 54],⟨areaIndex (0,4,7),true,(230657/1000000)⟩⟩, .regular ⟨.polynomial 12,[10, 50, 3],⟨areaIndex (0,3,9),true,(218911/500000)⟩⟩,
   .regular ⟨.polynomial 2,[29, 61, 51, 47, 8, 45, 20],⟨areaIndex (0,5,7),true,(214157/1000000)⟩⟩, .regular ⟨.polynomial 3,[28, 48, 30, 47, 8, 46, 21],⟨areaIndex (5,6,7),true,(10137/62500)⟩⟩,
   .regular ⟨.polynomial 8,[1, 53, 31],⟨areaIndex (0,5,9),true,(400157/1000000)⟩⟩, .regular ⟨.polynomial 9,[1, 32, 30],⟨areaIndex (5,6,9),true,(10881/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[28, 42, 5, 10, 4, 44, 39],⟨areaIndex (3,7,9),true,(129411/1000000)⟩⟩, .regular ⟨.polynomial 12,[16, 56, 0],⟨areaIndex (0,3,9),true,(440589/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(440589/1000000)⟩, ⟨areaIndex (3,7,9),true,(129411/1000000)⟩, ⟨areaIndex (5,6,9),true,(10881/31250)⟩,
   ⟨areaIndex (0,5,9),true,(400157/1000000)⟩, ⟨areaIndex (5,6,7),true,(10137/62500)⟩, ⟨areaIndex (0,5,7),true,(214157/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(218911/500000)⟩, ⟨areaIndex (0,4,7),true,(230657/1000000)⟩, ⟨areaIndex (3,5,7),false,(652533/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(60431/500000)⟩, ⟨areaIndex (3,7,9),true,(31661/250000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 2,[35, 67, 57, 53, 3, 51, 26],⟨areaIndex (0,5,7),true,(27031/125000)⟩⟩, .regular ⟨.polynomial 3,[34, 54, 36, 53, 3, 52, 27],⟨areaIndex (5,6,7),true,(81693/500000)⟩⟩,
   .regular ⟨.polynomial 8,[1, 59, 37],⟨areaIndex (0,5,9),true,(50281/125000)⟩⟩, .regular ⟨.polynomial 9,[1, 38, 36],⟨areaIndex (5,6,9),true,(174693/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[34, 48, 11, 16, 4, 50, 45],⟨areaIndex (3,7,9),true,(129703/1000000)⟩⟩, .regular ⟨.polynomial 12,[22, 62, 0],⟨areaIndex (0,3,9),true,(440881/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[41, 73, 63, 59, 3, 57, 32],⟨areaIndex (0,5,7),true,(216541/1000000)⟩⟩, .regular ⟨.polynomial 3,[40, 60, 42, 59, 3, 58, 33],⟨areaIndex (5,6,7),true,(81777/500000)⟩⟩,
   .regular ⟨.polynomial 8,[1, 65, 43],⟨areaIndex (0,5,9),true,(402541/1000000)⟩⟩, .regular ⟨.polynomial 9,[1, 44, 42],⟨areaIndex (5,6,9),true,(174777/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[40, 54, 17, 22, 4, 56, 51],⟨areaIndex (3,7,9),true,(64867/500000)⟩⟩, .regular ⟨.polynomial 12,[28, 68, 0],⟨areaIndex (0,3,9),true,(27557/62500)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(27557/62500)⟩, ⟨areaIndex (3,7,9),true,(64867/500000)⟩, ⟨areaIndex (5,6,9),true,(174777/500000)⟩,
   ⟨areaIndex (0,5,9),true,(402541/1000000)⟩, ⟨areaIndex (5,6,7),true,(81777/500000)⟩, ⟨areaIndex (0,5,7),true,(216541/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(440881/1000000)⟩, ⟨areaIndex (3,7,9),true,(129703/1000000)⟩, ⟨areaIndex (5,6,9),true,(174693/500000)⟩,
   ⟨areaIndex (0,5,9),true,(50281/125000)⟩, ⟨areaIndex (5,6,7),true,(81693/500000)⟩, ⟨areaIndex (0,5,7),true,(27031/125000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 2,[47, 79, 69, 65, 3, 63, 38],⟨areaIndex (0,5,7),true,(108291/500000)⟩⟩, .regular ⟨.polynomial 3,[46, 66, 48, 65, 3, 64, 39],⟨areaIndex (5,6,7),true,(163577/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[62, 0, 56, 57, 59, 53, 25],⟨areaIndex (4,6,7),true,(20441/200000)⟩⟩, .regular ⟨.polynomial 8,[2, 72, 50],⟨areaIndex (0,5,9),true,(201291/500000)⟩⟩,
   .regular ⟨.polynomial 14,[60, 59, 1],⟨areaIndex (2,4,6),true,(57641/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[47, 61, 24, 29, 5, 63, 58],⟨areaIndex (3,7,9),true,(129737/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[35, 75, 0],⟨areaIndex (0,3,9),true,(88183/200000)⟩⟩, .regular ⟨.polynomial 2,[54, 86, 76, 72, 3, 70, 45],⟨areaIndex (0,5,7),true,(54147/250000)⟩⟩,
   .regular ⟨.polynomial 8,[0, 77, 55],⟨areaIndex (0,5,9),true,(100647/250000)⟩⟩, .regular ⟨.polynomial 2,[56, 88, 78, 74, 0, 72, 47],⟨areaIndex (0,5,7),true,(216589/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[0, 79, 57],⟨areaIndex (0,5,9),true,(402589/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(402589/1000000)⟩, ⟨areaIndex (0,5,7),true,(216589/1000000)⟩, ⟨areaIndex (0,5,9),true,(100647/250000)⟩,
   ⟨areaIndex (0,5,7),true,(54147/250000)⟩, ⟨areaIndex (0,3,9),true,(88183/200000)⟩, ⟨areaIndex (3,7,9),true,(129737/1000000)⟩,
   ⟨areaIndex (2,4,6),true,(57641/200000)⟩, ⟨areaIndex (0,5,9),true,(201291/500000)⟩, ⟨areaIndex (4,6,7),true,(20441/200000)⟩,
   ⟨areaIndex (5,6,7),true,(163577/1000000)⟩, ⟨areaIndex (0,5,7),true,(108291/500000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(279/1000)⟩, ⟨areaIndex (0,3,9),true,(88183/200000)⟩,
   ⟨areaIndex (0,5,9),true,(402589/1000000)⟩, ⟨areaIndex (0,6,7),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(8251/50000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,4,6),true,(57641/200000)⟩, ⟨areaIndex (3,5,7),false,(652533/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
  have hb0 := seeds_hold S hbox hs
  have hb1 := replayFast_sound hs hx hr hb0 steps0_checked
  have hb2 := replayFast_sound hs hx hr hb1 steps1_checked
  have hb3 := replayFast_sound hs hx hr hb2 steps2_checked
  have hb4 := replayFast_sound hs hx hr hb3 steps3_checked
  have hsub : exported.all (state3.contains) = true := by decide +kernel
  intro e he
  exact hb4 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmhlStage1
