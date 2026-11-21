module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmppmpmLLpm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmllpmStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((24171/200000),(207077/1000000)), ((13223/125000),(401789/1000000)), ((789403/1000000),(175041/200000)), ((122473/200000),(22651/25000)), ((789403/1000000),(175041/200000)), ((456889/500000),(1)), ((127039/1000000),(224543/500000)), ((354709/1000000),(678199/1000000)), ((233661/500000),(782227/1000000)), ((240469/1000000),(578321/1000000)), ((215733/1000000),(679461/2000000)), ((184653/250000),(88673/100000)), ((929427/1000000),(1)), ((160819/1000000),(437319/1000000))]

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
   Bracket.fact (0,4,6) true, Bracket.fact (1,5,6) false, Bracket.fact (1,3,6) true,
   Bracket.fact (0,2,6) true, Bracket.fact (0,6,9) false, Bracket.fact (0,3,6) true,
   Bracket.fact (1,6,9) false, Bracket.fact (1,4,6) true, Bracket.fact (2,4,6) true,
   Bracket.fact (4,6,9) true, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (6,7,8) true, Bracket.fact (1,6,7) false, Bracket.fact (3,5,6) true,
   Bracket.fact (3,6,8) false, Bracket.fact (4,6,7) true, Bracket.fact (4,6,8) false,
   Bracket.fact (5,6,8) true, Bracket.fact (6,8,9) false, Bracket.fact (1,7,9) false,
   Bracket.fact (3,6,7) true, Bracket.fact (5,6,9) true, Bracket.fact (0,6,7) false,
   Bracket.fact (2,6,8) false, Bracket.fact (2,6,7) false, Bracket.fact (5,6,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(149043096319/200000000000)⟩, ⟨areaIndex (3,5,9),false,(18796300977/25000000000)⟩, ⟨areaIndex (2,5,8),false,(57817296897/200000000000)⟩,
   ⟨areaIndex (2,4,8),false,(41217/62500)⟩, ⟨areaIndex (2,4,5),false,(175041/200000)⟩, ⟨areaIndex (2,3,9),false,(156941306937/1000000000000)⟩,
   ⟨areaIndex (2,3,5),false,(23145692353/25000000000)⟩, ⟨areaIndex (0,8,9),false,(189313361597/250000000000)⟩, ⟨areaIndex (0,5,9),false,(175829/200000)⟩,
   ⟨areaIndex (0,5,8),false,(119468948169/400000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(107553076181/400000000000)⟩,
   ⟨areaIndex (4,6,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(179869/400000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(789403/1000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(168032370693/400000000000)⟩, ⟨areaIndex (2,3,4),true,(24959/200000)⟩,
   ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(347/500)⟩,
   ⟨areaIndex (0,3,5),true,(706701/1000000)⟩, ⟨areaIndex (0,2,8),true,(232134333023/500000000000)⟩, ⟨areaIndex (0,2,4),true,(789403/1000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (149043096319/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (18796300977/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (57817296897/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,8) true false
      [((1),[4, 11]), ((-1),[2, 11]), ((-1),[10]), ((1),[2])] (41217/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (175041/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (156941306937/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (23145692353/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,8,9) false false
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (189313361597/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (175829/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,8) false false
      [((1),[5, 10]), ((-1),[0, 10])] (119468948169/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,8,9) true true
      [((-1),[10, 13]), ((1),[10]), ((1),[4, 13]), ((1),[11, 12]), ((-1),[4, 11]), ((-1),[12])] (107553076181/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,8) true true
      [((-1),[4, 11]), ((1),[2, 11]), ((1),[10]), ((-1),[2])] (179869/400000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (789403/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (168032370693/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (24959/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,5) true true
      [((-1),[5]), ((1),[0])] (706701/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (232134333023/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (789403/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨5,0,3,8,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨5,2,4,8,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨8,2,4,5,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .six 2 7 0 5 8 9

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .affine (2,5,7,9)

def clause6 : Clause := [(relation6.index facts true).getD []]

def terms7 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause7 : Clause := [(terms7.index facts).getD []]

theorem clause7_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause7).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms7 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms7,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms8 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause8 : Clause := [(terms8.index facts).getD []]

theorem clause8_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause8).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms8 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms8,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation9 : Relation := .fan (2,5,9) 7

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .fan (3,5,9) 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨5,0,2,4,8⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨5,0,2,8,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .affine (2,3,5,9)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (4,5,6,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (4,5,7,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   clause7_holds S hs,
   clause8_holds S hs,
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[35, 22, 34, 25, 3],⟨areaIndex (0,2,7),true,(35359/200000)⟩⟩, .regular ⟨.polynomial 1,[30, 24, 28, 27, 7],⟨areaIndex (2,4,9),true,(116903/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[35, 12, 32, 19, 3],⟨areaIndex (0,5,8),true,(173259/1000000)⟩⟩, .regular ⟨.polynomial 2,[36, 13, 33, 20, 12],⟨areaIndex (3,5,9),true,(436147/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[30, 14, 27, 20, 4],⟨areaIndex (2,5,8),true,(33333/250000)⟩⟩, .regular ⟨.polynomial 4,[29, 17, 27, 21, 7],⟨areaIndex (4,7,8),true,(174579/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[3, 27, 16, 5, 36, 28, 13],⟨areaIndex (2,5,7),true,(64111/500000)⟩⟩, .regular ⟨.polynomial 6,[0, 28, 18],⟨areaIndex (2,5,9),true,(157111/500000)⟩⟩,
   .regular ⟨.polynomial 7,[40],⟨areaIndex (0,2,5),true,(347/500)⟩⟩, .regular ⟨.polynomial 8,[28],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[0, 27, 5, 38, 39, 14],⟨areaIndex (2,4,8),false,(319231/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[1, 28, 6, 39, 37, 30],⟨areaIndex (4,5,8),true,(94613/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(94613/1000000)⟩, ⟨areaIndex (2,4,8),false,(319231/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (0,2,5),true,(347/500)⟩, ⟨areaIndex (2,5,9),true,(157111/500000)⟩, ⟨areaIndex (2,5,7),true,(64111/500000)⟩,
   ⟨areaIndex (4,7,8),true,(174579/1000000)⟩, ⟨areaIndex (2,5,8),true,(33333/250000)⟩, ⟨areaIndex (3,5,9),true,(436147/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(173259/1000000)⟩, ⟨areaIndex (2,4,9),true,(116903/1000000)⟩, ⟨areaIndex (0,2,7),true,(35359/200000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[16, 0, 7, 36, 39, 30, 8],⟨areaIndex (3,8,9),true,(53861/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[2, 7, 35, 38, 39, 8],⟨areaIndex (2,5,7),true,(134407/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[15, 24, 1, 31, 43, 18, 12],⟨areaIndex (2,4,8),false,(628793/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[15, 25, 29, 3, 41, 7],⟨areaIndex (2,5,8),true,(17301/125000)⟩⟩,
   .regular ⟨.polynomial 9,[2, 37, 27],⟨areaIndex (2,5,9),true,(320407/1000000)⟩⟩, .regular ⟨.polynomial 10,[34, 4, 27],⟨areaIndex (3,5,9),true,(91061/200000)⟩⟩,
   .regular ⟨.polynomial 1,[47, 1, 45, 44, 8],⟨areaIndex (2,4,9),true,(125027/1000000)⟩⟩, .regular ⟨.polynomial 11,[10, 7, 51, 3, 23],⟨areaIndex (0,5,8),true,(7391/40000)⟩⟩,
   .regular ⟨.polynomial 11,[29, 24, 11, 8, 52],⟨areaIndex (2,5,8),false,(70511/250000)⟩⟩, .regular ⟨.polynomial 12,[12, 31, 1, 4, 29],⟨areaIndex (2,5,8),true,(35189/250000)⟩⟩,
   .regular ⟨.polynomial 13,[48, 39, 0, 41, 12],⟨areaIndex (4,5,8),true,(47687/500000)⟩⟩, .regular ⟨.polynomial 4,[47, 35, 45, 0, 2],⟨areaIndex (4,7,8),true,(179721/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(179721/1000000)⟩, ⟨areaIndex (4,5,8),true,(47687/500000)⟩, ⟨areaIndex (2,5,8),true,(35189/250000)⟩,
   ⟨areaIndex (2,5,8),false,(70511/250000)⟩, ⟨areaIndex (0,5,8),true,(7391/40000)⟩, ⟨areaIndex (2,4,9),true,(125027/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(91061/200000)⟩, ⟨areaIndex (2,5,9),true,(320407/1000000)⟩, ⟨areaIndex (2,5,8),true,(17301/125000)⟩,
   ⟨areaIndex (2,4,8),false,(628793/1000000)⟩, ⟨areaIndex (2,5,7),true,(134407/1000000)⟩, ⟨areaIndex (3,8,9),true,(53861/200000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 14,[14, 29, 7],⟨areaIndex (3,5,9),false,(148707/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[29, 2, 3, 49, 16, 57],⟨areaIndex (0,5,8),true,(4681/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[30, 3, 4, 50, 53, 44, 8],⟨areaIndex (3,8,9),true,(279149/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[12, 3, 49, 52, 53, 5],⟨areaIndex (2,5,7),true,(34393/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[3, 38, 1, 45, 57, 32, 9],⟨areaIndex (2,4,8),false,(31251/50000)⟩⟩, .regular ⟨.polynomial 9,[1, 50, 40],⟨areaIndex (2,5,9),true,(80893/250000)⟩⟩,
   .regular ⟨.polynomial 10,[47, 3, 40],⟨areaIndex (3,5,9),true,(465149/1000000)⟩⟩, .regular ⟨.polynomial 1,[60, 1, 58, 57, 21],⟨areaIndex (2,4,9),true,(62731/500000)⟩⟩,
   .regular ⟨.polynomial 11,[41, 36, 23, 9, 64],⟨areaIndex (2,5,8),false,(281283/1000000)⟩⟩, .regular ⟨.polynomial 12,[24, 43, 7, 3, 41],⟨areaIndex (2,5,8),true,(17791/125000)⟩⟩,
   .regular ⟨.polynomial 13,[60, 51, 0, 53, 24],⟨areaIndex (4,5,8),true,(19107/200000)⟩⟩, .regular ⟨.polynomial 4,[59, 47, 57, 0, 2],⟨areaIndex (4,7,8),true,(9013/50000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(9013/50000)⟩, ⟨areaIndex (4,5,8),true,(19107/200000)⟩, ⟨areaIndex (2,5,8),true,(17791/125000)⟩,
   ⟨areaIndex (2,5,8),false,(281283/1000000)⟩, ⟨areaIndex (2,4,9),true,(62731/500000)⟩, ⟨areaIndex (3,5,9),true,(465149/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(80893/250000)⟩, ⟨areaIndex (2,4,8),false,(31251/50000)⟩, ⟨areaIndex (2,5,7),true,(34393/250000)⟩,
   ⟨areaIndex (3,8,9),true,(279149/1000000)⟩, ⟨areaIndex (0,5,8),true,(4681/25000)⟩, ⟨areaIndex (3,5,9),false,(148707/200000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 14,[26, 41, 6],⟨areaIndex (3,5,9),false,(74037/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[41, 2, 3, 61, 28, 69],⟨areaIndex (0,5,8),true,(37723/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[42, 3, 4, 62, 65, 56, 7],⟨areaIndex (3,8,9),true,(142103/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[10, 3, 61, 64, 65, 5],⟨areaIndex (2,5,7),true,(138637/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[3, 50, 1, 57, 69, 44, 8],⟨areaIndex (2,4,8),false,(77987/125000)⟩⟩, .regular ⟨.polynomial 9,[1, 62, 52],⟨areaIndex (2,5,9),true,(324637/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[59, 3, 52],⟨areaIndex (3,5,9),true,(235103/500000)⟩⟩, .regular ⟨.polynomial 1,[72, 1, 70, 69, 33],⟨areaIndex (2,4,9),true,(125609/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[53, 48, 35, 9, 76],⟨areaIndex (2,5,8),false,(140561/500000)⟩⟩, .regular ⟨.polynomial 12,[36, 55, 7, 3, 53],⟨areaIndex (2,5,8),true,(143063/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[72, 63, 0, 65, 36],⟨areaIndex (4,5,8),true,(95611/1000000)⟩⟩, .regular ⟨.polynomial 4,[71, 59, 69, 0, 2],⟨areaIndex (4,7,8),true,(180389/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(180389/1000000)⟩, ⟨areaIndex (4,5,8),true,(95611/1000000)⟩, ⟨areaIndex (2,5,8),true,(143063/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(140561/500000)⟩, ⟨areaIndex (2,4,9),true,(125609/1000000)⟩, ⟨areaIndex (3,5,9),true,(235103/500000)⟩,
   ⟨areaIndex (2,5,9),true,(324637/1000000)⟩, ⟨areaIndex (2,4,8),false,(77987/125000)⟩, ⟨areaIndex (2,5,7),true,(138637/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(142103/500000)⟩, ⟨areaIndex (0,5,8),true,(37723/200000)⟩, ⟨areaIndex (3,5,9),false,(74037/100000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 14,[38, 53, 6],⟨areaIndex (3,5,9),false,(147861/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[53, 2, 3, 73, 40, 81],⟨areaIndex (0,5,8),true,(94629/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[54, 3, 4, 74, 77, 68, 7],⟨areaIndex (3,8,9),true,(57361/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[10, 3, 73, 76, 77, 5],⟨areaIndex (2,5,7),true,(34749/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[3, 62, 1, 69, 81, 56, 8],⟨areaIndex (2,4,8),false,(124703/200000)⟩⟩, .regular ⟨.polynomial 9,[1, 74, 64],⟨areaIndex (2,5,9),true,(81249/250000)⟩⟩,
   .regular ⟨.polynomial 10,[71, 3, 64],⟨areaIndex (3,5,9),true,(94561/200000)⟩⟩, .regular ⟨.polynomial 1,[84, 1, 82, 81, 45],⟨areaIndex (2,4,9),true,(62829/500000)⟩⟩,
   .regular ⟨.polynomial 11,[65, 60, 47, 9, 88],⟨areaIndex (2,5,8),false,(140523/500000)⟩⟩, .regular ⟨.polynomial 12,[48, 67, 7, 3, 65],⟨areaIndex (2,5,8),true,(71689/500000)⟩⟩,
   .regular ⟨.polynomial 13,[84, 75, 0, 77, 48],⟨areaIndex (4,5,8),true,(95643/1000000)⟩⟩, .regular ⟨.polynomial 4,[83, 71, 81, 0, 2],⟨areaIndex (4,7,8),true,(5639/31250)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(5639/31250)⟩, ⟨areaIndex (4,5,8),true,(95643/1000000)⟩, ⟨areaIndex (2,5,8),true,(71689/500000)⟩,
   ⟨areaIndex (2,5,8),false,(140523/500000)⟩, ⟨areaIndex (2,4,9),true,(62829/500000)⟩, ⟨areaIndex (3,5,9),true,(94561/200000)⟩,
   ⟨areaIndex (2,5,9),true,(81249/250000)⟩, ⟨areaIndex (2,4,8),false,(124703/200000)⟩, ⟨areaIndex (2,5,7),true,(34749/250000)⟩,
   ⟨areaIndex (3,8,9),true,(57361/200000)⟩, ⟨areaIndex (0,5,8),true,(94629/500000)⟩, ⟨areaIndex (3,5,9),false,(147861/200000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 14,[50, 65, 6],⟨areaIndex (3,5,9),false,(369473/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[65, 2, 3, 85, 52, 93],⟨areaIndex (0,5,8),true,(189533/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[66, 3, 4, 86, 89, 80, 7],⟨areaIndex (3,8,9),true,(14407/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[10, 3, 85, 88, 89, 5],⟨areaIndex (2,5,7),true,(17391/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[3, 74, 1, 81, 93, 68, 8],⟨areaIndex (2,4,8),false,(623387/1000000)⟩⟩, .regular ⟨.polynomial 9,[1, 86, 76],⟨areaIndex (2,5,9),true,(40641/125000)⟩⟩,
   .regular ⟨.polynomial 10,[83, 3, 76],⟨areaIndex (3,5,9),true,(23707/50000)⟩⟩, .regular ⟨.polynomial 1,[96, 1, 94, 93, 57],⟨areaIndex (2,4,9),true,(31419/250000)⟩⟩,
   .regular ⟨.polynomial 11,[77, 72, 59, 9, 100],⟨areaIndex (2,5,8),false,(140507/500000)⟩⟩, .regular ⟨.polynomial 12,[60, 79, 7, 3, 77],⟨areaIndex (2,5,8),true,(35877/250000)⟩⟩,
   .regular ⟨.polynomial 13,[96, 87, 0, 89, 60],⟨areaIndex (4,5,8),true,(11957/125000)⟩⟩, .regular ⟨.polynomial 4,[95, 83, 93, 0, 2],⟨areaIndex (4,7,8),true,(180473/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(180473/1000000)⟩, ⟨areaIndex (4,5,8),true,(11957/125000)⟩, ⟨areaIndex (2,5,8),true,(35877/250000)⟩,
   ⟨areaIndex (2,5,8),false,(140507/500000)⟩, ⟨areaIndex (2,4,9),true,(31419/250000)⟩, ⟨areaIndex (3,5,9),true,(23707/50000)⟩,
   ⟨areaIndex (2,5,9),true,(40641/125000)⟩, ⟨areaIndex (2,4,8),false,(623387/1000000)⟩, ⟨areaIndex (2,5,7),true,(17391/125000)⟩,
   ⟨areaIndex (3,8,9),true,(14407/50000)⟩, ⟨areaIndex (0,5,8),true,(189533/1000000)⟩, ⟨areaIndex (3,5,9),false,(369473/500000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 14,[62, 77, 6],⟨areaIndex (3,5,9),false,(369407/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[77, 2, 3, 97, 64, 105],⟨areaIndex (0,5,8),true,(94823/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[78, 3, 4, 98, 101, 92, 7],⟨areaIndex (3,8,9),true,(144413/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[10, 3, 97, 100, 101, 5],⟨areaIndex (2,5,7),true,(17397/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[3, 86, 1, 93, 105, 80, 8],⟨areaIndex (2,4,8),false,(31167/50000)⟩⟩, .regular ⟨.polynomial 9,[1, 98, 88],⟨areaIndex (2,5,9),true,(40647/125000)⟩⟩,
   .regular ⟨.polynomial 10,[95, 3, 88],⟨areaIndex (3,5,9),true,(237413/500000)⟩⟩, .regular ⟨.polynomial 1,[108, 1, 106, 105, 69],⟨areaIndex (2,4,9),true,(125683/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[89, 84, 71, 9, 112],⟨areaIndex (2,5,8),false,(281001/1000000)⟩⟩, .regular ⟨.polynomial 12,[72, 91, 7, 3, 89],⟨areaIndex (2,5,8),true,(3589/25000)⟩⟩,
   .regular ⟨.polynomial 13,[108, 99, 0, 101, 72],⟨areaIndex (4,5,8),true,(47831/500000)⟩⟩, .regular ⟨.polynomial 4,[107, 95, 105, 0, 2],⟨areaIndex (4,7,8),true,(180483/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(180483/1000000)⟩, ⟨areaIndex (4,5,8),true,(47831/500000)⟩, ⟨areaIndex (2,5,8),true,(3589/25000)⟩,
   ⟨areaIndex (2,5,8),false,(281001/1000000)⟩, ⟨areaIndex (2,4,9),true,(125683/1000000)⟩, ⟨areaIndex (3,5,9),true,(237413/500000)⟩,
   ⟨areaIndex (2,5,9),true,(40647/125000)⟩, ⟨areaIndex (2,4,8),false,(31167/50000)⟩, ⟨areaIndex (2,5,7),true,(17397/125000)⟩,
   ⟨areaIndex (3,8,9),true,(144413/500000)⟩, ⟨areaIndex (0,5,8),true,(94823/500000)⟩, ⟨areaIndex (3,5,9),false,(369407/500000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 14,[74, 89, 6],⟨areaIndex (3,5,9),false,(369383/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[89, 2, 3, 109, 76, 117],⟨areaIndex (0,5,8),true,(47423/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[90, 3, 4, 110, 113, 104, 7],⟨areaIndex (3,8,9),true,(144589/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[10, 3, 109, 112, 113, 5],⟨areaIndex (2,5,7),true,(69597/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[3, 98, 1, 105, 117, 92, 8],⟨areaIndex (2,4,8),false,(623323/1000000)⟩⟩, .regular ⟨.polynomial 9,[1, 110, 100],⟨areaIndex (2,5,9),true,(162597/500000)⟩⟩,
   .regular ⟨.polynomial 10,[107, 3, 100],⟨areaIndex (3,5,9),true,(237589/500000)⟩⟩, .regular ⟨.polynomial 1,[120, 1, 118, 117, 81],⟨areaIndex (2,4,9),true,(25137/200000)⟩⟩,
   .regular ⟨.polynomial 11,[101, 96, 83, 9, 124],⟨areaIndex (2,5,8),false,(56199/200000)⟩⟩, .regular ⟨.polynomial 12,[84, 103, 7, 3, 101],⟨areaIndex (2,5,8),true,(143581/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[120, 111, 0, 113, 84],⟨areaIndex (4,5,8),true,(5979/62500)⟩⟩, .regular ⟨.polynomial 4,[119, 107, 117, 0, 2],⟨areaIndex (4,7,8),true,(22561/125000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(22561/125000)⟩, ⟨areaIndex (4,5,8),true,(5979/62500)⟩, ⟨areaIndex (2,5,8),true,(143581/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(56199/200000)⟩, ⟨areaIndex (2,4,9),true,(25137/200000)⟩, ⟨areaIndex (3,5,9),true,(237589/500000)⟩,
   ⟨areaIndex (2,5,9),true,(162597/500000)⟩, ⟨areaIndex (2,4,8),false,(623323/1000000)⟩, ⟨areaIndex (2,5,7),true,(69597/500000)⟩,
   ⟨areaIndex (3,8,9),true,(144589/500000)⟩, ⟨areaIndex (0,5,8),true,(47423/250000)⟩, ⟨areaIndex (3,5,9),false,(369383/500000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 14,[86, 101, 6],⟨areaIndex (3,5,9),false,(184687/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[101, 2, 3, 121, 88, 129],⟨areaIndex (0,5,8),true,(189711/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[102, 3, 4, 122, 125, 116, 7],⟨areaIndex (3,8,9),true,(289359/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[10, 3, 121, 124, 125, 5],⟨areaIndex (2,5,7),true,(139201/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[3, 110, 1, 117, 129, 104, 8],⟨areaIndex (2,4,8),false,(155829/250000)⟩⟩, .regular ⟨.polynomial 9,[1, 122, 112],⟨areaIndex (2,5,9),true,(325201/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[119, 3, 112],⟨areaIndex (3,5,9),true,(475359/1000000)⟩⟩, .regular ⟨.polynomial 1,[132, 1, 130, 129, 93],⟨areaIndex (2,4,9),true,(62843/500000)⟩⟩,
   .regular ⟨.polynomial 15,[130, 126, 129, 10, 3],⟨areaIndex (2,5,7),true,(139203/1000000)⟩⟩, .regular ⟨.polynomial 11,[114, 109, 96, 10, 137],⟨areaIndex (2,5,8),false,(280993/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[97, 116, 8, 4, 114],⟨areaIndex (2,5,8),true,(143589/1000000)⟩⟩, .regular ⟨.polynomial 13,[133, 124, 0, 126, 97],⟨areaIndex (4,5,8),true,(19133/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(19133/200000)⟩, ⟨areaIndex (2,5,8),true,(143589/1000000)⟩, ⟨areaIndex (2,5,8),false,(280993/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(139203/1000000)⟩, ⟨areaIndex (2,4,9),true,(62843/500000)⟩, ⟨areaIndex (3,5,9),true,(475359/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(325201/1000000)⟩, ⟨areaIndex (2,4,8),false,(155829/250000)⟩, ⟨areaIndex (2,5,7),true,(139201/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(289359/1000000)⟩, ⟨areaIndex (0,5,8),true,(189711/1000000)⟩, ⟨areaIndex (3,5,9),false,(184687/250000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 4,[132, 120, 130, 0, 2],⟨areaIndex (4,7,8),true,(180489/1000000)⟩⟩, .regular ⟨.polynomial 14,[99, 114, 7],⟨areaIndex (3,5,9),false,(738741/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[2, 125, 123],⟨areaIndex (4,5,6),true,(56333/200000)⟩⟩, .regular ⟨.polynomial 17,[3, 2, 123],⟨areaIndex (4,5,7),true,(184577/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[116, 0, 7, 137, 147, 103],⟨areaIndex (0,2,7),true,(199301/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[117, 5, 6, 137, 104, 145],⟨areaIndex (0,5,8),true,(94859/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[118, 6, 7, 138, 141, 132, 11],⟨areaIndex (3,8,9),true,(72363/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[14, 6, 137, 140, 141, 8],⟨areaIndex (2,5,7),true,(34801/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[6, 126, 1, 133, 145, 120, 12],⟨areaIndex (2,4,8),false,(311657/500000)⟩⟩, .regular ⟨.polynomial 9,[1, 138, 128],⟨areaIndex (2,5,9),true,(81301/250000)⟩⟩,
   .regular ⟨.polynomial 10,[135, 3, 128],⟨areaIndex (3,5,9),true,(118863/250000)⟩⟩, .regular ⟨.polynomial 11,[128, 123, 110, 11, 151],⟨areaIndex (2,5,8),false,(8781/31250)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(8781/31250)⟩, ⟨areaIndex (3,5,9),true,(118863/250000)⟩, ⟨areaIndex (2,5,9),true,(81301/250000)⟩,
   ⟨areaIndex (2,4,8),false,(311657/500000)⟩, ⟨areaIndex (2,5,7),true,(34801/250000)⟩, ⟨areaIndex (3,8,9),true,(72363/250000)⟩,
   ⟨areaIndex (0,5,8),true,(94859/500000)⟩, ⟨areaIndex (0,2,7),true,(199301/1000000)⟩, ⟨areaIndex (4,5,7),true,(184577/500000)⟩,
   ⟨areaIndex (4,5,6),true,(56333/200000)⟩, ⟨areaIndex (3,5,9),false,(738741/1000000)⟩, ⟨areaIndex (4,7,8),true,(180489/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 12,[111, 130, 6, 2, 128],⟨areaIndex (2,5,8),true,(17949/125000)⟩⟩, .regular ⟨.polynomial 4,[145, 133, 143, 13, 1],⟨areaIndex (4,7,8),true,(18049/100000)⟩⟩,
   .regular ⟨.polynomial 17,[14, 0, 134],⟨areaIndex (4,5,7),true,(73831/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[127, 15, 2, 147, 114, 155],⟨areaIndex (0,5,8),true,(4743/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,5, true⟩,[7, 2, 146, 149, 115, 156, 0],⟨areaIndex (0,5,7),true,(410981/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(410981/1000000)⟩, ⟨areaIndex (0,5,8),true,(4743/25000)⟩, ⟨areaIndex (4,5,7),true,(73831/200000)⟩,
   ⟨areaIndex (4,7,8),true,(18049/100000)⟩, ⟨areaIndex (2,5,8),true,(17949/125000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(347/500)⟩, ⟨areaIndex (0,2,7),true,(199301/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(347/500)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(410981/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(4743/25000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (3,5,9),true,(118863/250000)⟩,
   ⟨areaIndex (4,5,6),true,(56333/200000)⟩, ⟨areaIndex (4,5,7),true,(73831/200000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state10.contains) = true := by decide +kernel
  intro e he
  exact hb11 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmllpmStage1
