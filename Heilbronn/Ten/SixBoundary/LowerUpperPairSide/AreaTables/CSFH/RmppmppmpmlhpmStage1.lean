module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmppmpmLHpm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmlhpmStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((24489/200000),(99067/500000)), ((26493/250000),(198051/500000)), ((790833/1000000),(865481/1000000)), ((131523/200000),(113039/125000)), ((790833/1000000),(865481/1000000)), ((924311/1000000),(1)), ((118951/1000000),(234561/500000)), ((35051/100000),(755107/1000000)), ((273963/500000),(772489/1000000)), ((279443/1000000),(570161/1000000)), ((679461/2000000),(271289/500000)), ((625359/1000000),(218623/250000)), ((235733/250000),(1)), ((42599/200000),(114923/250000))]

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
   Bracket.fact (6,7,8) true, Bracket.fact (0,6,7) false, Bracket.fact (1,6,7) false,
   Bracket.fact (1,7,9) false, Bracket.fact (3,5,6) true, Bracket.fact (3,6,7) true,
   Bracket.fact (4,6,7) true, Bracket.fact (5,6,8) true, Bracket.fact (5,6,9) true,
   Bracket.fact (2,6,8) false, Bracket.fact (6,8,9) false, Bracket.fact (2,6,7) false,
   Bracket.fact (5,6,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(195141539297/500000000000)⟩, ⟨areaIndex (2,5,9),false,(143176650859/250000000000)⟩, ⟨areaIndex (2,4,9),false,(209167/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(1051501/2000000)⟩, ⟨areaIndex (2,4,5),false,(865481/1000000)⟩, ⟨areaIndex (2,3,4),false,(209167/1000000)⟩,
   ⟨areaIndex (1,2,4),false,(759509/1000000)⟩, ⟨areaIndex (0,5,9),false,(175511/200000)⟩, ⟨areaIndex (0,4,9),false,(16118901437/20000000000)⟩,
   ⟨areaIndex (0,3,5),false,(175511/200000)⟩, ⟨areaIndex (0,2,3),false,(404658820809/500000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(106823349141/250000000000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(790833/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(134519/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(493408950597/2000000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(347/500)⟩, ⟨areaIndex (0,2,9),true,(18706723689/100000000000)⟩, ⟨areaIndex (0,2,8),true,(25323486957/62500000000)⟩,
   ⟨areaIndex (0,2,4),true,(790833/1000000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(4478950881/25000000000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (195141539297/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (143176650859/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (209167/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,8) true false
      [((1),[4, 11]), ((-1),[2, 11]), ((-1),[10]), ((1),[2])] (1051501/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (865481/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (209167/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (759509/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (175511/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (16118901437/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (175511/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (404658820809/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (106823349141/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (790833/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (134519/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (493408950597/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,9) true true
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (18706723689/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (25323486957/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (790833/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (4478950881/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨2,0,3,4,9⟩

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,3,4,7,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨5,0,3,4,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .six 2 4 0 1 3 7

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .six 5 8 0 2 4 9

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 5 9 2 4 7 8

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .affine (2,4,7,8)

def clause7 : Clause := [(relation7.index facts false).getD []]

def terms8 : SignedPoly := [((-1),[(2,8,9),(2,4,8)]), ((1023/1000),[(2,8,9)]), ((-1023/1000),[(2,4,9)])]

def clause8 : Clause := [(terms8.index facts).getD []]

theorem clause8_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause8).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms8 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 9) (c := 3) (d := 4) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms8,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms9 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause9 : Clause := [(terms9.index facts).getD []]

theorem clause9_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause9).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms9 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms9,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation10 : Relation := .fan (2,4,8) 7

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .fan (2,5,9) 7

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨5,0,2,8,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨4,2,3,8,9⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 8 9 0 2 4 5

def clause15 : Clause := [(relation15.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   clause8_holds S hs,
   clause9_holds S hs,
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[33, 25, 31, 26, 10],⟨areaIndex (2,4,9),true,(7623/62500)⟩⟩, .regular ⟨.polynomial 1,[34, 22, 33, 24, 4],⟨areaIndex (0,2,7),true,(211561/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[28, 22, 27, 25, 4],⟨areaIndex (2,3,7),true,(101159/1000000)⟩⟩, .regular ⟨.polynomial 3,[33, 18, 31, 21, 12],⟨areaIndex (4,5,8),true,(24923/250000)⟩⟩,
   .regular ⟨.polynomial 4,[39, 27, 31, 37, 38, 30, 10],⟨areaIndex (0,3,7),true,(33811/250000)⟩⟩, .regular ⟨.polynomial 5,[38, 17, 4, 33, 36, 1, 13],⟨areaIndex (2,5,8),true,(15173/100000)⟩⟩,
   .regular ⟨.polynomial 6,[29, 18, 27, 20, 28, 19, 7],⟨areaIndex (4,7,8),true,(64897/500000)⟩⟩, .regular ⟨.polynomial 7,[30, 28, 0],⟨areaIndex (2,4,8),true,(157897/500000)⟩⟩,
   .support 8 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [27, 11] ⟨areaIndex (2,4,9),true,(135613/1000000)⟩, .regular ⟨.polynomial 9,[39],⟨areaIndex (0,2,5),true,(347/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[20, 7, 5, 8, 39, 2, 27],⟨areaIndex (4,7,8),true,(13023/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[14, 0, 32, 34, 35, 5],⟨areaIndex (2,5,7),true,(166729/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(166729/1000000)⟩, ⟨areaIndex (4,7,8),true,(13023/100000)⟩, ⟨areaIndex (0,2,5),true,(347/500)⟩,
   ⟨areaIndex (2,4,9),true,(135613/1000000)⟩, ⟨areaIndex (2,4,8),true,(157897/500000)⟩, ⟨areaIndex (4,7,8),true,(64897/500000)⟩,
   ⟨areaIndex (2,5,8),true,(15173/100000)⟩, ⟨areaIndex (0,3,7),true,(33811/250000)⟩, ⟨areaIndex (4,5,8),true,(24923/250000)⟩,
   ⟨areaIndex (2,3,7),true,(101159/1000000)⟩, ⟨areaIndex (0,2,7),true,(211561/1000000)⟩, ⟨areaIndex (2,4,9),true,(7623/62500)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,2,4, true⟩,[12, 23, 32, 33, 15, 3],⟨areaIndex (2,4,7),false,(1943/8000)⟩⟩, .regular ⟨.polynomial 10,[36, 34, 2],⟨areaIndex (2,4,8),true,(31623/100000)⟩⟩,
   .regular ⟨.polynomial 11,[2, 34, 27],⟨areaIndex (2,5,9),true,(352729/1000000)⟩⟩, .regular ⟨.polynomial 12,[5, 27, 43, 0, 22],⟨areaIndex (2,5,8),true,(172709/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[39, 28, 37, 30, 2, 29, 17],⟨areaIndex (4,7,8),true,(849/6250)⟩⟩, .regular ⟨.polynomial 7,[40, 38, 0],⟨areaIndex (2,4,8),true,(4023/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[21, 1, 39, 41, 42, 2],⟨areaIndex (2,5,7),true,(4261/25000)⟩⟩, .regular ⟨.polynomial 11,[0, 39, 32],⟨areaIndex (2,5,9),true,(8911/25000)⟩⟩,
   .regular ⟨.polynomial 12,[10, 32, 48, 0, 27],⟨areaIndex (2,5,8),true,(21719/125000)⟩⟩, .regular ⟨.polynomial 6,[44, 33, 42, 35, 3, 34, 22],⟨areaIndex (4,7,8),true,(136751/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[45, 43, 0],⟨areaIndex (2,4,8),true,(322751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[26, 1, 44, 46, 47, 2],⟨areaIndex (2,5,7),true,(273/1600)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(273/1600)⟩, ⟨areaIndex (2,4,8),true,(322751/1000000)⟩, ⟨areaIndex (4,7,8),true,(136751/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(21719/125000)⟩, ⟨areaIndex (2,5,9),true,(8911/25000)⟩, ⟨areaIndex (2,5,7),true,(4261/25000)⟩,
   ⟨areaIndex (2,4,8),true,(4023/12500)⟩, ⟨areaIndex (4,7,8),true,(849/6250)⟩, ⟨areaIndex (2,5,8),true,(172709/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(352729/1000000)⟩, ⟨areaIndex (2,4,8),true,(31623/100000)⟩, ⟨areaIndex (2,4,7),false,(1943/8000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 11,[0, 44, 37],⟨areaIndex (2,5,9),true,(2853/8000)⟩⟩, .regular ⟨.polynomial 12,[15, 37, 53, 0, 32],⟨areaIndex (2,5,8),true,(43451/250000)⟩⟩,
   .regular ⟨.polynomial 6,[49, 38, 47, 40, 3, 39, 27],⟨areaIndex (4,7,8),true,(136899/1000000)⟩⟩, .regular ⟨.polynomial 7,[50, 48, 0],⟨areaIndex (2,4,8),true,(322899/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[31, 1, 49, 51, 52, 2],⟨areaIndex (2,5,7),true,(85317/500000)⟩⟩, .regular ⟨.polynomial 11,[0, 49, 42],⟨areaIndex (2,5,9),true,(178317/500000)⟩⟩,
   .regular ⟨.polynomial 12,[20, 42, 58, 0, 37],⟨areaIndex (2,5,8),true,(173807/1000000)⟩⟩, .regular ⟨.polynomial 6,[54, 43, 52, 45, 3, 44, 32],⟨areaIndex (4,7,8),true,(136923/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[55, 53, 0],⟨areaIndex (2,4,8),true,(322923/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[36, 1, 54, 56, 57, 2],⟨areaIndex (2,5,7),true,(34127/200000)⟩⟩,
   .regular ⟨.polynomial 13,[67, 0, 24, 57, 38],⟨areaIndex (0,2,7),true,(230491/1000000)⟩⟩, .regular ⟨.polynomial 6,[58, 47, 56, 49, 2, 48, 36],⟨areaIndex (4,7,8),true,(136927/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(136927/1000000)⟩, ⟨areaIndex (0,2,7),true,(230491/1000000)⟩, ⟨areaIndex (2,5,7),true,(34127/200000)⟩,
   ⟨areaIndex (2,4,8),true,(322923/1000000)⟩, ⟨areaIndex (4,7,8),true,(136923/1000000)⟩, ⟨areaIndex (2,5,8),true,(173807/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(178317/500000)⟩, ⟨areaIndex (2,5,7),true,(85317/500000)⟩, ⟨areaIndex (2,4,8),true,(322899/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(136899/1000000)⟩, ⟨areaIndex (2,5,8),true,(43451/250000)⟩, ⟨areaIndex (2,5,9),true,(2853/8000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 7,[59, 57, 0],⟨areaIndex (2,4,8),true,(322927/1000000)⟩⟩, .regular ⟨.polynomial 14,[0, 53, 28, 54, 42],⟨areaIndex (4,8,9),true,(50969/250000)⟩⟩,
   .regular ⟨.polynomial 15,[71, 50, 68, 57, 28, 0, 42],⟨areaIndex (0,8,9),true,(23609/50000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(23609/50000)⟩, ⟨areaIndex (4,8,9),true,(50969/250000)⟩, ⟨areaIndex (2,4,8),true,(322927/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(230491/1000000)⟩, ⟨areaIndex (0,8,9),true,(23609/50000)⟩, ⟨areaIndex (2,4,7),false,(1943/8000)⟩,
   ⟨areaIndex (2,4,8),true,(322927/1000000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmlhpmStage1
