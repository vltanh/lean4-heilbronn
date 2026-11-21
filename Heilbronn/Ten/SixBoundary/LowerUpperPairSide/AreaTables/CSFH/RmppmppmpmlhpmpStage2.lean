module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmppmpmLHpmp-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmlhpmpStage2

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((31159/250000),(185781/1000000)), ((106241/1000000),(354051/1000000)), ((792813/1000000),(426147/500000)), ((721307/1000000),(22537/25000)), ((792813/1000000),(426147/500000)), ((187771/200000),(1)), ((59741/500000),(236783/1000000)), ((613561/1000000),(750729/1000000)), ((616213/1000000),(379661/500000)), ((308971/1000000),(1503/3125)), ((679461/2000000),(484153/1000000)), ((712273/1000000),(87353/100000)), ((958483/1000000),(1)), ((34107/125000),(113299/250000))]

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
   Bracket.fact (0,4,6) true, Bracket.fact (1,5,6) false, Bracket.fact (6,7,9) true,
   Bracket.fact (1,3,6) true, Bracket.fact (0,2,6) true, Bracket.fact (0,6,9) false,
   Bracket.fact (0,3,6) true, Bracket.fact (1,6,9) false, Bracket.fact (1,4,6) true,
   Bracket.fact (2,4,6) true, Bracket.fact (4,6,9) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (6,7,8) true, Bracket.fact (0,6,7) false,
   Bracket.fact (0,6,8) false, Bracket.fact (1,6,7) false, Bracket.fact (1,6,8) false,
   Bracket.fact (1,7,9) false, Bracket.fact (2,6,7) false, Bracket.fact (2,6,8) false,
   Bracket.fact (3,5,6) true, Bracket.fact (3,6,7) true, Bracket.fact (3,6,8) false,
   Bracket.fact (4,6,7) true, Bracket.fact (5,6,7) true, Bracket.fact (5,6,8) true,
   Bracket.fact (5,6,9) true, Bracket.fact (6,8,9) false, Bracket.fact (4,6,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,6),false,(164679820533/500000000000)⟩, ⟨areaIndex (3,5,6),false,(4683345417/12500000000)⟩, ⟨areaIndex (2,8,9),false,(19315961839/50000000000)⟩,
   ⟨areaIndex (2,4,8),false,(1025127/2000000)⟩, ⟨areaIndex (1,4,5),false,(426147/500000)⟩, ⟨areaIndex (0,5,9),false,(218841/250000)⟩,
   ⟨areaIndex (0,4,9),false,(37892662857/50000000000)⟩, ⟨areaIndex (0,4,8),false,(170445006717/500000000000)⟩, ⟨areaIndex (0,4,5),false,(93258435627/125000000000)⟩,
   ⟨areaIndex (0,3,5),false,(218841/250000)⟩, ⟨areaIndex (6,7,9),true,(93/1000)⟩, ⟨areaIndex (4,6,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,6),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,6),true,(55603/100000)⟩, ⟨areaIndex (2,4,5),true,(792813/1000000)⟩, ⟨areaIndex (2,3,4),true,(73853/500000)⟩,
   ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,6,8),true,(93/1000)⟩,
   ⟨areaIndex (0,6,7),true,(193710227983/1000000000000)⟩, ⟨areaIndex (0,5,8),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(347/500)⟩,
   ⟨areaIndex (0,3,5),true,(376537/500000)⟩, ⟨areaIndex (0,2,8),true,(961050348033/2000000000000)⟩, ⟨areaIndex (0,2,6),true,(180673515291/500000000000)⟩,
   ⟨areaIndex (0,2,5),true,(298523428581/500000000000)⟩, ⟨areaIndex (0,2,4),true,(792813/1000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,6) true false
      [((-1),[4, 7]), ((-1),[5, 6]), ((1),[4, 5]), ((1),[6])] (164679820533/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,6) true false
      [((-1),[7]), ((-1),[5, 6]), ((1),[5]), ((1),[3, 6])] (4683345417/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (19315961839/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,8) true false
      [((1),[4, 11]), ((-1),[2, 11]), ((-1),[10]), ((1),[2])] (1025127/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (426147/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (218841/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (37892662857/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,8) true false
      [((1),[4, 11]), ((-1),[0, 4]), ((-1),[10]), ((1),[0, 10])] (170445006717/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (93258435627/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (218841/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,6) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,6) true true
      [((-1),[4, 7]), ((1),[2, 7]), ((1),[6]), ((-1),[2])] (55603/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (792813/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (73853/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,6,7) false true
      [((1),[6, 9]), ((-1),[0, 6]), ((-1),[7, 8]), ((1),[0, 8])] (193710227983/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,5) true true
      [((-1),[5]), ((1),[0])] (376537/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (961050348033/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,6) true true
      [((-1),[2, 7]), ((1),[0, 2]), ((-1),[0, 6])] (180673515291/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (298523428581/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (792813/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,6,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (4,5,6) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨4,2,3,6,8⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨4,2,5,6,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨5,0,1,4,6⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨5,0,3,4,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨6,0,4,5,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨8,0,2,4,6⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨8,0,4,5,6⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 0 2 4 5 6 8

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 2 8 0 6 7 9

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 3 5 0 4 6 8

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 4 6 0 3 5 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 6 8 0 2 4 5

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .affine (0,5,6,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (4,5,6,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def terms16 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   clause16_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[24, 22, 10],⟨areaIndex (0,6,9),true,(37971/100000)⟩⟩, .regular ⟨.polynomial 1,[1, 13, 12],⟨areaIndex (5,6,8),false,(448/3125)⟩⟩,
   .regular ⟨.polynomial 2,[22, 13, 20, 17, 5],⟨areaIndex (3,4,6),true,(63843/500000)⟩⟩, .regular ⟨.polynomial 3,[22, 14, 21, 15, 3],⟨areaIndex (2,4,8),true,(380867/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[36, 17, 30, 25, 8],⟨areaIndex (0,5,6),true,(106171/1000000)⟩⟩, .regular ⟨.polynomial 5,[31, 19, 30, 21, 14],⟨areaIndex (4,5,8),true,(25843/250000)⟩⟩,
   .regular ⟨.polynomial 6,[1, 17, 29, 19, 4],⟨areaIndex (0,4,6),true,(124933/500000)⟩⟩, .regular ⟨.polynomial 7,[35, 18, 30, 3, 14],⟨areaIndex (2,6,8),true,(47/200)⟩⟩,
   .regular ⟨.polynomial 8,[33, 19, 31, 2, 15],⟨areaIndex (5,6,8),true,(26079/250000)⟩⟩, .regular ⟨.polynomial 9,[0, 40, 20, 39, 3, 38, 9],⟨areaIndex (0,2,8),true,(533099/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[20, 0, 32, 2, 9, 27, 12],⟨areaIndex (0,6,7),true,(69079/250000)⟩⟩, .regular ⟨.polynomial 11,[4, 25, 22, 38, 34, 27, 12],⟨areaIndex (0,4,8),true,(136017/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(136017/500000)⟩, ⟨areaIndex (0,6,7),true,(69079/250000)⟩, ⟨areaIndex (0,2,8),true,(533099/1000000)⟩,
   ⟨areaIndex (5,6,8),true,(26079/250000)⟩, ⟨areaIndex (2,6,8),true,(47/200)⟩, ⟨areaIndex (0,4,6),true,(124933/500000)⟩,
   ⟨areaIndex (4,5,8),true,(25843/250000)⟩, ⟨areaIndex (0,5,6),true,(106171/1000000)⟩, ⟨areaIndex (2,4,8),true,(380867/1000000)⟩,
   ⟨areaIndex (3,4,6),true,(63843/500000)⟩, ⟨areaIndex (5,6,8),false,(448/3125)⟩, ⟨areaIndex (0,6,9),true,(37971/100000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[39, 23, 26, 5, 37, 9, 12],⟨areaIndex (0,3,8),true,(195679/500000)⟩⟩, .regular ⟨.polynomial 13,[44, 4, 32, 36, 43, 24, 21],⟨areaIndex (2,6,8),true,(284103/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[9, 37, 5],⟨areaIndex (0,5,8),true,(303487/1000000)⟩⟩, .regular ⟨.polynomial 15,[9, 26, 6],⟨areaIndex (4,5,6),true,(18793/62500)⟩⟩,
   .regular ⟨.polynomial 16,[42],⟨areaIndex (0,2,5),true,(347/500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,4,5, false⟩,[26, 31, 2, 4, 43, 33],⟨areaIndex (4,5,8),true,(52987/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,0,9, true⟩,[26, 2, 13, 11, 24, 23],⟨areaIndex (0,6,9),false,(505843/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,0,2, false⟩,[27, 1, 4, 7, 50, 2],⟨areaIndex (0,2,8),true,(575551/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,2,8, false⟩,[1, 30, 42, 9, 0, 6, 22],⟨areaIndex (2,7,8),false,(4311/50000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,7,8),false,(4311/50000)⟩, ⟨areaIndex (0,2,8),true,(575551/1000000)⟩, ⟨areaIndex (0,6,9),false,(505843/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(52987/500000)⟩, ⟨areaIndex (0,2,5),true,(347/500)⟩, ⟨areaIndex (4,5,6),true,(18793/62500)⟩,
   ⟨areaIndex (0,5,8),true,(303487/1000000)⟩, ⟨areaIndex (2,6,8),true,(284103/1000000)⟩, ⟨areaIndex (0,3,8),true,(195679/500000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
  have hb0 := seeds_hold S hbox hs
  have hb1 := replayFast_sound hs hx hr hb0 steps0_checked
  have hb2 := replayFast_sound hs hx hr hb1 steps1_checked
  exact false_of_endpoints (l := 38) (u := 0)
    (index := areaIndex (2,7,8)) (low := (93/1000))
    (high := (4311/50000)) hb2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmlhpmpStage2
