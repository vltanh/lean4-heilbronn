module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmmmppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmppmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(721/1000)), ((21139/200000),(201211/500000)), ((206651/500000),(881577/1000000)), ((606061/1000000),(907/1000)), ((21139/200000),(87531/100000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((20401/62500),(881851/1000000)), ((119863/1000000),(683183/1000000)), ((21133/200000),(393461/500000)), ((264237/1000000),(448587/500000)), ((71/100),(1)), ((119863/1000000),(374243/500000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false,
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true,
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,7,9) false, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(480781457/500000000)⟩, ⟨areaIndex (2,3,4),false,(865697549/1000000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (480781457/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (865697549/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (140788110957/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (17125169761/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,4,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (0,4,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (2,3,5) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨4,0,7,8,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨9,0,4,7,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 4 9 0 1 3 7

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .affine (0,4,7,9)

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .affine (2,4,5,8)

def clause9 : Clause := [(relation9.index facts true).getD []]

def terms10 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause10 : Clause := [(terms10.index facts).getD []]

theorem clause10_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause10).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms10 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms10,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms11 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause11 : Clause := [(terms11.index facts).getD []]

theorem clause11_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause11).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms11 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms11,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms12 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause12 : Clause := [(terms12.index facts).getD []]

theorem clause12_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause12).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms12 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms12,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation13 : Relation := .fan (0,8,9) 7

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .fan (1,2,3) 7

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .fan (2,3,4) 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .fan (2,4,5) 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (2,3,5,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,3,7,9)

def clause18 : Clause := [(relation18.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   clause10_holds S hbox hs,
   clause11_holds S hs,
   clause12_holds S hs,
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[4, 34, 10],⟨areaIndex (0,4,7),false,(694137/1000000)⟩⟩, .regular ⟨.polynomial 1,[5, 38, 10],⟨areaIndex (0,8,9),false,(694137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[2, 27, 23],⟨areaIndex (3,5,7),false,(775563/1000000)⟩⟩, .regular ⟨.polynomial 3,[29, 26, 28, 27, 4],⟨areaIndex (2,5,7),true,(104527/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[41, 14, 40, 15, 3],⟨areaIndex (4,8,9),true,(105441/1000000)⟩⟩, .regular ⟨.polynomial 5,[31, 13, 1, 20, 2],⟨areaIndex (2,5,8),true,(95753/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[42, 13, 40, 1, 4],⟨areaIndex (4,7,9),true,(26777/250000)⟩⟩, .regular ⟨.polynomial 7,[51, 0, 37, 43, 48, 23, 9],⟨areaIndex (0,3,7),true,(102351/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[12, 42, 1],⟨areaIndex (0,4,7),false,(680029/1000000)⟩⟩, .regular ⟨.polynomial 9,[31, 3, 21],⟨areaIndex (2,4,5),true,(281753/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[0],⟨areaIndex (2,4,9),false,(718247/1000000)⟩⟩, .regular ⟨.polynomial 11,[29],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,4,9),false,(718247/1000000)⟩, ⟨areaIndex (2,4,5),true,(281753/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(680029/1000000)⟩, ⟨areaIndex (0,3,7),true,(102351/1000000)⟩, ⟨areaIndex (4,7,9),true,(26777/250000)⟩,
   ⟨areaIndex (2,5,8),true,(95753/1000000)⟩, ⟨areaIndex (4,8,9),true,(105441/1000000)⟩, ⟨areaIndex (2,5,7),true,(104527/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(775563/1000000)⟩, ⟨areaIndex (0,8,9),false,(694137/1000000)⟩, ⟨areaIndex (0,4,7),false,(694137/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[2],⟨areaIndex (2,3,4),false,(718247/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[18, 26, 47, 5, 58, 45, 44],⟨areaIndex (1,2,7),true,(4599/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[5, 25, 49, 51, 50, 7],⟨areaIndex (4,8,9),true,(54779/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[19, 0, 48, 52, 19],⟨areaIndex (0,8,9),false,(677579/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[20, 1, 49, 53, 22, 5],⟨areaIndex (2,8,9),false,(127867/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[1, 24, 51, 52, 56, 34, 33],⟨areaIndex (3,4,7),true,(118529/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[2, 25, 52, 53, 54, 3],⟨areaIndex (4,7,9),true,(110291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[22, 32, 47, 49, 59, 57, 52],⟨areaIndex (0,7,8),true,(117573/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[7, 2, 43, 45, 65, 64, 63],⟨areaIndex (0,1,7),true,(4191/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[8, 3, 44, 46, 47, 11],⟨areaIndex (2,5,7),true,(63171/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 4, 45, 47, 10, 40],⟨areaIndex (3,5,7),false,(330039/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[6, 30, 42, 43, 50, 40, 39],⟨areaIndex (3,4,7),true,(15007/125000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(15007/125000)⟩, ⟨areaIndex (3,5,7),false,(330039/500000)⟩, ⟨areaIndex (2,5,7),true,(63171/500000)⟩,
   ⟨areaIndex (0,1,7),true,(4191/40000)⟩, ⟨areaIndex (0,7,8),true,(117573/1000000)⟩, ⟨areaIndex (4,7,9),true,(110291/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(118529/1000000)⟩, ⟨areaIndex (2,8,9),false,(127867/200000)⟩, ⟨areaIndex (0,8,9),false,(677579/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(54779/500000)⟩, ⟨areaIndex (1,2,7),true,(4599/40000)⟩, ⟨areaIndex (2,3,4),false,(718247/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[1, 32, 38, 39, 68, 66, 3],⟨areaIndex (0,1,8),true,(26421/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 33, 39, 40, 51, 3],⟨areaIndex (2,5,8),true,(115579/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[30, 60, 7],⟨areaIndex (0,4,7),false,(338423/500000)⟩⟩, .regular ⟨.polynomial 13,[7, 61, 34],⟨areaIndex (0,8,9),true,(303573/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[14, 58, 53],⟨areaIndex (1,2,3),true,(12039/40000)⟩⟩, .regular ⟨.polynomial 15,[54, 52, 5],⟨areaIndex (2,3,4),true,(38257/125000)⟩⟩,
   .regular ⟨.polynomial 16,[52, 4, 42],⟨areaIndex (2,4,5),true,(301579/1000000)⟩⟩, .regular ⟨.polynomial 3,[57, 54, 56, 0, 18],⟨areaIndex (2,5,7),true,(128909/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[69, 13, 68, 43, 5],⟨areaIndex (4,8,9),true,(110511/1000000)⟩⟩, .regular ⟨.polynomial 5,[59, 41, 1, 48, 10],⟨areaIndex (2,5,8),true,(115941/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[70, 41, 68, 1, 18],⟨areaIndex (4,7,9),true,(110421/1000000)⟩⟩, .regular ⟨.polynomial 7,[79, 0, 65, 71, 14, 51, 37],⟨areaIndex (0,3,7),true,(10421/100000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(10421/100000)⟩, ⟨areaIndex (4,7,9),true,(110421/1000000)⟩, ⟨areaIndex (2,5,8),true,(115941/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(110511/1000000)⟩, ⟨areaIndex (2,5,7),true,(128909/1000000)⟩, ⟨areaIndex (2,4,5),true,(301579/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(38257/125000)⟩, ⟨areaIndex (1,2,3),true,(12039/40000)⟩, ⟨areaIndex (0,8,9),true,(303573/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(338423/500000)⟩, ⟨areaIndex (2,5,8),true,(115579/1000000)⟩, ⟨areaIndex (0,1,8),true,(26421/250000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 8,[40, 70, 1],⟨areaIndex (0,4,7),false,(169179/250000)⟩⟩, .regular ⟨.polynomial 9,[59, 3, 49],⟨areaIndex (2,4,5),true,(301941/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[0],⟨areaIndex (2,4,9),false,(698059/1000000)⟩⟩, .regular ⟨.polynomial 12,[1],⟨areaIndex (2,3,4),false,(698059/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[45, 53, 74, 4, 85, 11, 71],⟨areaIndex (1,2,7),true,(29393/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[4, 52, 21, 78, 77, 6],⟨areaIndex (4,8,9),true,(2211/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[46, 0, 14, 79, 46],⟨areaIndex (0,8,9),false,(676587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[47, 1, 15, 80, 49, 4],⟨areaIndex (2,8,9),false,(623789/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[1, 51, 78, 24, 80, 2],⟨areaIndex (4,7,9),true,(110589/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[48, 58, 73, 75, 20, 83, 17],⟨areaIndex (0,7,8),true,(24499/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[6, 22, 69, 71, 91, 90, 89],⟨areaIndex (0,1,7),true,(26279/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[7, 23, 70, 72, 73, 9],⟨areaIndex (2,5,7),true,(26537/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(26537/200000)⟩, ⟨areaIndex (0,1,7),true,(26279/250000)⟩, ⟨areaIndex (0,7,8),true,(24499/200000)⟩,
   ⟨areaIndex (4,7,9),true,(110589/1000000)⟩, ⟨areaIndex (2,8,9),false,(623789/1000000)⟩, ⟨areaIndex (0,8,9),false,(676587/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(2211/20000)⟩, ⟨areaIndex (1,2,7),true,(29393/250000)⟩, ⟨areaIndex (2,3,4),false,(698059/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(698059/1000000)⟩, ⟨areaIndex (2,4,5),true,(301941/1000000)⟩, ⟨areaIndex (0,4,7),false,(169179/250000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 24, 71, 73, 36, 66],⟨areaIndex (3,5,7),false,(652937/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[5, 56, 68, 69, 19, 66, 65],⟨areaIndex (3,4,7),true,(31191/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[1, 58, 64, 65, 94, 92, 3],⟨areaIndex (0,1,8),true,(105871/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 59, 65, 66, 77, 3],⟨areaIndex (2,5,8),true,(117747/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[56, 86, 7],⟨areaIndex (0,4,7),false,(169137/250000)⟩⟩, .regular ⟨.polynomial 13,[7, 87, 60],⟨areaIndex (0,8,9),true,(61699/200000)⟩⟩,
   .regular ⟨.polynomial 14,[13, 84, 79],⟨areaIndex (1,2,3),true,(75893/250000)⟩⟩, .regular ⟨.polynomial 15,[80, 78, 5],⟨areaIndex (2,3,4),true,(77691/250000)⟩⟩,
   .regular ⟨.polynomial 16,[78, 4, 68],⟨areaIndex (2,4,5),true,(303747/1000000)⟩⟩, .regular ⟨.polynomial 3,[83, 80, 82, 0, 17],⟨areaIndex (2,5,7),true,(66463/500000)⟩⟩,
   .regular ⟨.polynomial 4,[95, 13, 94, 69, 5],⟨areaIndex (4,8,9),true,(553/5000)⟩⟩, .regular ⟨.polynomial 5,[85, 67, 1, 74, 10],⟨areaIndex (2,5,8),true,(117781/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(117781/1000000)⟩, ⟨areaIndex (4,8,9),true,(553/5000)⟩, ⟨areaIndex (2,5,7),true,(66463/500000)⟩,
   ⟨areaIndex (2,4,5),true,(303747/1000000)⟩, ⟨areaIndex (2,3,4),true,(77691/250000)⟩, ⟨areaIndex (1,2,3),true,(75893/250000)⟩,
   ⟨areaIndex (0,8,9),true,(61699/200000)⟩, ⟨areaIndex (0,4,7),false,(169137/250000)⟩, ⟨areaIndex (2,5,8),true,(117747/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(105871/1000000)⟩, ⟨areaIndex (3,4,7),true,(31191/250000)⟩, ⟨areaIndex (3,5,7),false,(652937/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 6,[96, 67, 94, 1, 17],⟨areaIndex (4,7,9),true,(22119/200000)⟩⟩, .regular ⟨.polynomial 7,[105, 0, 91, 97, 14, 77, 63],⟨areaIndex (0,3,7),true,(104279/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[66, 96, 1],⟨areaIndex (0,4,7),false,(338271/500000)⟩⟩, .regular ⟨.polynomial 17,[51, 3, 78],⟨areaIndex (2,3,8),false,(696219/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[86, 4, 76],⟨areaIndex (2,4,5),true,(303781/1000000)⟩⟩, .regular ⟨.polynomial 10,[0],⟨areaIndex (2,4,9),false,(696219/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[1],⟨areaIndex (2,3,4),false,(696219/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[72, 80, 101, 5, 112, 12, 98],⟨areaIndex (1,2,7),true,(117879/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[5, 79, 22, 105, 104, 7],⟨areaIndex (4,8,9),true,(55301/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[73, 0, 15, 106, 73],⟨areaIndex (0,8,9),false,(135307/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[74, 1, 16, 107, 76, 4],⟨areaIndex (2,8,9),false,(311187/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[1, 78, 105, 25, 107, 2],⟨areaIndex (4,7,9),true,(27651/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(27651/250000)⟩, ⟨areaIndex (2,8,9),false,(311187/500000)⟩, ⟨areaIndex (0,8,9),false,(135307/200000)⟩,
   ⟨areaIndex (4,8,9),true,(55301/500000)⟩, ⟨areaIndex (1,2,7),true,(117879/1000000)⟩, ⟨areaIndex (2,3,4),false,(696219/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(696219/1000000)⟩, ⟨areaIndex (2,4,5),true,(303781/1000000)⟩, ⟨areaIndex (2,3,8),false,(696219/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(338271/500000)⟩, ⟨areaIndex (0,3,7),true,(104279/1000000)⟩, ⟨areaIndex (4,7,9),true,(22119/200000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[75, 85, 100, 102, 21, 110, 18],⟨areaIndex (0,7,8),true,(12317/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[6, 23, 96, 98, 99, 8],⟨areaIndex (2,5,7),true,(66641/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 24, 97, 99, 62, 92],⟨areaIndex (3,5,7),false,(326133/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[11, 89, 95, 100, 120, 119, 24],⟨areaIndex (0,1,7),true,(26293/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[5, 83, 95, 96, 20, 93, 92],⟨areaIndex (3,4,7),true,(6277/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 85, 91, 92, 121, 119, 1],⟨areaIndex (0,1,8),true,(26473/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 86, 92, 93, 104, 4],⟨areaIndex (2,5,8),true,(117953/1000000)⟩⟩, .regular ⟨.polynomial 0,[83, 113, 7],⟨areaIndex (0,4,7),false,(676533/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[7, 114, 87],⟨areaIndex (0,8,9),true,(30917/100000)⟩⟩, .regular ⟨.polynomial 14,[13, 111, 106],⟨areaIndex (1,2,3),true,(303879/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[107, 105, 5],⟨areaIndex (2,3,4),true,(15577/50000)⟩⟩, .regular ⟨.polynomial 16,[105, 4, 95],⟨areaIndex (2,4,5),true,(303953/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(303953/1000000)⟩, ⟨areaIndex (2,3,4),true,(15577/50000)⟩, ⟨areaIndex (1,2,3),true,(303879/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(30917/100000)⟩, ⟨areaIndex (0,4,7),false,(676533/1000000)⟩, ⟨areaIndex (2,5,8),true,(117953/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(26473/250000)⟩, ⟨areaIndex (3,4,7),true,(6277/50000)⟩, ⟨areaIndex (0,1,7),true,(26293/250000)⟩,
   ⟨areaIndex (3,5,7),false,(326133/500000)⟩, ⟨areaIndex (2,5,7),true,(66641/500000)⟩, ⟨areaIndex (0,7,8),true,(12317/100000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 3,[110, 107, 109, 0, 17],⟨areaIndex (2,5,7),true,(26661/200000)⟩⟩, .regular ⟨.polynomial 4,[122, 13, 121, 96, 5],⟨areaIndex (4,8,9),true,(22121/200000)⟩⟩,
   .regular ⟨.polynomial 5,[112, 94, 1, 101, 11],⟨areaIndex (2,5,8),true,(117957/1000000)⟩⟩, .regular ⟨.polynomial 6,[123, 94, 121, 1, 17],⟨areaIndex (4,7,9),true,(22121/200000)⟩⟩,
   .regular ⟨.polynomial 7,[132, 0, 118, 124, 12, 104, 90],⟨areaIndex (0,3,7),true,(52143/500000)⟩⟩, .regular ⟨.polynomial 17,[77, 2, 104],⟨areaIndex (2,3,8),false,(696043/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[112, 3, 102],⟨areaIndex (2,4,5),true,(303957/1000000)⟩⟩, .regular ⟨.polynomial 10,[0],⟨areaIndex (2,4,9),false,(696043/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[1],⟨areaIndex (2,3,4),false,(696043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[98, 106, 127, 4, 138, 11, 124],⟨areaIndex (1,2,7),true,(23583/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[98, 8, 13, 131, 100, 2],⟨areaIndex (2,8,9),false,(622239/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[98, 108, 123, 125, 17, 133, 14],⟨areaIndex (0,7,8),true,(61631/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(61631/500000)⟩, ⟨areaIndex (2,8,9),false,(622239/1000000)⟩, ⟨areaIndex (1,2,7),true,(23583/200000)⟩,
   ⟨areaIndex (2,3,4),false,(696043/1000000)⟩, ⟨areaIndex (2,4,9),false,(696043/1000000)⟩, ⟨areaIndex (2,4,5),true,(303957/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(696043/1000000)⟩, ⟨areaIndex (0,3,7),true,(52143/500000)⟩, ⟨areaIndex (4,7,9),true,(22121/200000)⟩,
   ⟨areaIndex (2,5,8),true,(117957/1000000)⟩, ⟨areaIndex (4,8,9),true,(22121/200000)⟩, ⟨areaIndex (2,5,7),true,(26661/200000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[3, 19, 119, 121, 122, 5],⟨areaIndex (2,5,7),true,(133339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[4, 20, 120, 122, 85, 115],⟨areaIndex (3,5,7),false,(326101/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[8, 112, 118, 123, 143, 142, 20],⟨areaIndex (0,1,7),true,(105177/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[4, 106, 118, 119, 16, 116, 115],⟨areaIndex (3,4,7),true,(125663/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 108, 114, 115, 144, 142, 1],⟨areaIndex (0,1,8),true,(52947/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 109, 115, 116, 127, 4],⟨areaIndex (2,5,8),true,(117973/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[6, 136, 109],⟨areaIndex (0,8,9),true,(154631/500000)⟩⟩, .regular ⟨.polynomial 14,[9, 133, 128],⟨areaIndex (1,2,3),true,(60783/200000)⟩⟩,
   .regular ⟨.polynomial 15,[129, 127, 4],⟨areaIndex (2,3,4),true,(311663/1000000)⟩⟩, .regular ⟨.polynomial 16,[127, 3, 117],⟨areaIndex (2,4,5),true,(303973/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[150, 18, 136, 142, 7, 122, 108],⟨areaIndex (0,3,7),true,(104287/1000000)⟩⟩, .regular ⟨.polynomial 18,[0, 141, 120],⟨areaIndex (0,3,9),true,(290287/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(290287/1000000)⟩, ⟨areaIndex (0,3,7),true,(104287/1000000)⟩, ⟨areaIndex (2,4,5),true,(303973/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(311663/1000000)⟩, ⟨areaIndex (1,2,3),true,(60783/200000)⟩, ⟨areaIndex (0,8,9),true,(154631/500000)⟩,
   ⟨areaIndex (2,5,8),true,(117973/1000000)⟩, ⟨areaIndex (0,1,8),true,(52947/500000)⟩, ⟨areaIndex (3,4,7),true,(125663/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(105177/1000000)⟩, ⟨areaIndex (3,5,7),false,(326101/500000)⟩, ⟨areaIndex (2,5,7),true,(133339/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 10,[2],⟨areaIndex (2,4,9),false,(696027/1000000)⟩⟩, .regular ⟨.polynomial 12,[3],⟨areaIndex (2,3,4),false,(696027/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[115, 123, 144, 3, 155, 6, 141],⟨areaIndex (1,2,7),true,(117919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[115, 25, 8, 148, 117, 2],⟨areaIndex (2,8,9),false,(622227/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[115, 125, 140, 142, 11, 150, 9],⟨areaIndex (0,7,8),true,(61637/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[3, 13, 136, 138, 139, 7],⟨areaIndex (2,5,7),true,(4167/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[4, 14, 137, 139, 102, 132],⟨areaIndex (3,5,7),false,(163049/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[3, 122, 134, 135, 10, 132, 131],⟨areaIndex (3,4,7),true,(62841/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[1, 124, 130, 131, 142, 2],⟨areaIndex (2,5,8),true,(4719/40000)⟩⟩, .regular ⟨.polynomial 13,[4, 151, 124],⟨areaIndex (0,8,9),true,(154637/500000)⟩⟩,
   .regular ⟨.polynomial 14,[7, 148, 143],⟨areaIndex (1,2,3),true,(303919/1000000)⟩⟩, .regular ⟨.polynomial 15,[144, 142, 3],⟨areaIndex (2,3,4),true,(155841/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(155841/500000)⟩, ⟨areaIndex (1,2,3),true,(303919/1000000)⟩, ⟨areaIndex (0,8,9),true,(154637/500000)⟩,
   ⟨areaIndex (2,5,8),true,(4719/40000)⟩, ⟨areaIndex (3,4,7),true,(62841/500000)⟩, ⟨areaIndex (3,5,7),false,(163049/250000)⟩,
   ⟨areaIndex (2,5,7),true,(4167/31250)⟩, ⟨areaIndex (0,7,8),true,(61637/500000)⟩, ⟨areaIndex (2,8,9),false,(622227/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(117919/1000000)⟩, ⟨areaIndex (2,3,4),false,(696027/1000000)⟩, ⟨areaIndex (2,4,9),false,(696027/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 16,[142, 3, 132],⟨areaIndex (2,4,5),true,(12159/40000)⟩⟩, .regular ⟨.polynomial 10,[0],⟨areaIndex (2,4,9),false,(27841/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[127, 135, 156, 15, 167, 3, 153],⟨areaIndex (1,2,7),true,(737/6250)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[127, 37, 5, 160, 129, 1],⟨areaIndex (2,8,9),false,(24889/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[127, 137, 152, 154, 23, 162, 6],⟨areaIndex (0,7,8),true,(30819/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 132, 144, 145, 5, 142, 141],⟨areaIndex (3,4,7),true,(25137/200000)⟩⟩,
   .regular ⟨.polynomial 13,[1, 160, 133],⟨areaIndex (0,8,9),true,(77319/250000)⟩⟩, .regular ⟨.polynomial 14,[4, 157, 152],⟨areaIndex (1,2,3),true,(3799/12500)⟩⟩,
   .regular ⟨.polynomial 15,[153, 151, 2],⟨areaIndex (2,3,4),true,(62337/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(62337/200000)⟩, ⟨areaIndex (1,2,3),true,(3799/12500)⟩, ⟨areaIndex (0,8,9),true,(77319/250000)⟩,
   ⟨areaIndex (3,4,7),true,(25137/200000)⟩, ⟨areaIndex (0,7,8),true,(30819/250000)⟩, ⟨areaIndex (2,8,9),false,(24889/40000)⟩,
   ⟨areaIndex (1,2,7),true,(737/6250)⟩, ⟨areaIndex (2,4,9),false,(27841/40000)⟩, ⟨areaIndex (2,4,5),true,(12159/40000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(290287/1000000)⟩, ⟨areaIndex (0,8,9),true,(77319/250000)⟩, ⟨areaIndex (1,2,3),true,(3799/12500)⟩,
   ⟨areaIndex (1,2,7),true,(737/6250)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (2,3,4),true,(62337/200000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hbox hs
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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmppmStage0
